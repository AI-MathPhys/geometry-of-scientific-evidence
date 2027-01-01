"""CIFAR-10H one-bit design. Run 'fit' and 'evaluate' as separate invocations."""
import json
from pathlib import Path
import sys
import numpy as np
from predict import images, verify, digest, NAMES, HASHES
from solver import solve

HERE = Path(__file__).resolve().parent
FROZEN = ['clip.csv', 'grid.csv', 'decoders.json', 'development.json']
SOURCE = ['analysis.py', 'predict.py', 'solver.py', 'protocol.md']


def save(path, obj):
    path.write_text(json.dumps(obj, indent=2, allow_nan=False) + '\n', encoding='utf8', newline='\n')


def hashes(out):
    return {**{name: digest(out / name) for name in FROZEN},
            **{name: digest(HERE / name) for name in SOURCE}, **HASHES}


def load(data, out, test):
    y, _ = images(data)
    rng = np.random.default_rng(20261229)
    order = np.stack([rng.permutation(np.where(y == i)[0]) for i in range(10)])
    assert np.array_equal(np.sort(order.ravel()), np.arange(10000))
    ids = order[:, 500:] if test else order[:, :500]
    m = np.loadtxt(out / 'clip.csv', dtype=int, skiprows=1)
    assert m.shape == (10000,) and ((0 <= m) & (m < 10)).all()
    h = np.load(verify(data / 'cifar10h-probs.npy'), allow_pickle=False)[ids]
    counts = np.load(verify(data / 'cifar10h-counts.npy'), allow_pickle=False)[ids]
    assert h.shape == (10, 500, 10) and np.min(counts) >= 0
    assert np.allclose(h, counts / counts.sum(2, keepdims=True), rtol=0, atol=1e-12)
    assert np.max(abs(h.sum(2)-1)) < 1e-12 and np.min(h) >= 0
    return m[ids], h, int(counts.sum()), ids


def bit(mask):
    return (mask >> np.arange(10)) & 1


def channel(p, mask):
    if mask == 'full':
        return p.reshape(10, 100)
    return (p @ np.eye(2)[bit(mask)]).reshape(10, 20)


def losses(m, h, rules):
    # Compute each image's expected error over the recorded human vote,
    # policy randomization and review coin, retaining the within-image pairing.
    results = {}
    states = np.arange(10)[:, None]
    for name, rule in rules.items():
        a, b, mask = np.array(rule['a']), np.array(rule['b']), rule['mask']
        for dec in (a, b):
            assert np.min(dec) >= -1e-8 and np.max(abs(dec.sum(1)-1)) < 1e-8
        free = a[m, states]
        if mask is None:
            acc = free
        else:
            paid = b.reshape(10, -1, 10)[m, :, states]
            votes = h if mask == 'full' else h @ np.eye(2)[bit(mask)]
            acc = .5 * (free + (votes * paid).sum(-1))
        results[name] = 1 - acc
    return results


def summarize(rows, seed):
    measures = {}
    for name, e in rows.items():
        by_class = e.mean(1)
        measures[name] = dict(worst=float(by_class.max()), macro=float(by_class.mean()),
                              hardest=NAMES[by_class.argmax()], classes=by_class.tolist())
    errors = np.stack([rows[k] for k in ['J','S','R']], axis=-1)
    all_values = np.concatenate([errors, errors[:,:,1:] - errors[:,:,:1]], axis=2)
    rng = np.random.default_rng(seed)
    mu = all_values.mean(1)
    stats = np.zeros(10000)
    for c, samples in enumerate(all_values):
        centered = samples - mu[c]
        for start in range(0, len(stats), 500):
            ix = rng.integers(0, 500, (500, 500))
            deviations = np.abs(centered[ix].mean(axis=1)).max(axis=1)
            stats[start:start+500] = np.maximum(stats[start:start+500], deviations)
    radius = float(np.quantile(stats, .95, method='higher'))
    contrasts = {}
    for col, name in enumerate(['S', 'R'], 1):
        delta = mu[:,col+2]
        gain = measures[name]['worst'] - measures['J']['worst']
        # min(d) <= max(r+d)-max(r) <= max(d)
        lo = max(gain-2*radius, float(delta.min())-radius)
        hi = min(gain+2*radius, float(delta.max())+radius)
        identical = bool(np.array_equal(errors[:,:,col], errors[:,:,0]))
        contrasts[name+'-J'] = dict(gain=gain, bounds=[lo,hi], paired_class_gains=delta.tolist(),
                                    identical_image_losses=identical)
    return dict(errors=measures, contrasts=contrasts, band_radius=radius, bootstrap_seed=seed)


def fit(data, out):
    assert not (out/'freeze.json').exists()
    m, h, n, ids = load(data, out, False)
    p = np.einsum('yim,yih->ymh',np.eye(10)[m],h) / 500
    a = p.sum(-1)
    v0, dec0, _ = solve(a)
    grid = []
    for mask in range(1,512):
        b = channel(p, mask)
        v1 = solve(b)[0]
        j = solve(a,b)[0]
        s = solve(a,b,(v0,v1))[0]
        assert s <= j + 1e-8 and s >= (v0+v1)/2 - 1e-8
        grid.append([mask, v1, j, s])
    grid = np.array(grid)
    np.savetxt(out/'grid.csv',grid,delimiter=',',header='mask,paid_acc,joint_acc,separate_acc',
               fmt=['%d','%.14f','%.14f','%.14f'], comments='')
    js = np.where(grid[:,2] >= grid[:,2].max()-1e-8)[0]
    ss = np.where(grid[:,3] >= grid[:,3].max()-1e-8)[0]
    rs = ss[grid[ss,2] >= grid[ss,2].max()-1e-8]
    def policy(mask, a_rule, b_rule):
        return dict(mask=mask, a=a_rule.tolist(), b=b_rule.tolist())
    rules = {'raw':policy(None,np.eye(10),np.eye(10)), 'free':policy(None,dec0,dec0)}
    for label, idx in [('J',js[0]),('S',ss[0]),('R',rs[0]),('full',None)]:
        mask = int(idx+1) if idx is not None else 'full'
        floors = (v0, grid[idx,1]) if label == 'S' else None
        _, left, right = solve(a, channel(p,mask),floors)
        rules[label] = policy(mask,left,right)
    if js[0] == rs[0]:
        assert rules['J'] == rules['R']
    save(out/'decoders.json',rules)
    details = summarize(losses(m,h,rules), 20261231)
    for label, idx in [('J',js[0]),('S',ss[0]),('R',rs[0])]:
        assert abs(1 - details['errors'][label]['worst'] - grid[idx,3 if label=='S' else 2]) < 2e-8
    details.update(n_votes=n, selected={k:r['mask'] for k,r in rules.items()},
                   joint_ties=(js+1).tolist(), separate_ties=(ss+1).tolist(),
                   restricted_ties=(rs+1).tolist(), classes=NAMES)
    save(out/'development.json',details)
    save(out/'freeze.json',hashes(out))
    print('Locked',digest(out/'freeze.json'),details['selected'],details['band_radius'])


def evaluate(data, out):
    if hashes(out) != json.loads((out/'freeze.json').read_text()):
        raise ValueError('Change after freeze')
    m, h, n, _ = load(data,out,True)
    rules = json.loads((out/'decoders.json').read_text())
    details = summarize(losses(m,h,rules),20261230)
    details.update(n_votes=n,freeze=digest(out/'freeze.json'),classes=NAMES)
    save(out/'heldout.json',details)
    print({k:(r['worst'],r['macro'],r['hardest']) for k,r in details['errors'].items()})
    print(details['contrasts'])


if __name__=='__main__':
    {'fit':fit, 'evaluate':evaluate}[sys.argv[1]](Path(sys.argv[2]),Path(sys.argv[3]))
