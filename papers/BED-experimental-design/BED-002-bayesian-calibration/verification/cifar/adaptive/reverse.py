"""Reviewer follow-up. Train once on N and score on H with conditional bands."""
from experiment import BITS, channel, fit, score
import json
import numpy as np
from pathlib import Path
import sys


def save(path, obj):
    path.write_text(json.dumps(obj, indent=2, allow_nan=False)+'\n', encoding='utf8', newline='\n')


def bands(errors, seed, draws):
    # One simultaneous band over 7 quantities per true class. The estimated
    # policy and its unlabeled queue normalization are fixed during resampling.
    data = np.stack(errors, axis=-1)
    mu = data.mean(1)
    rng = np.random.default_rng(seed)
    maxima = np.zeros(draws)
    n = data.shape[1]
    for y in range(10):
        centered = data[y]-mu[y]
        for start in range(0, draws, 100):
            rows = slice(start, min(draws, start+100))
            ix = rng.integers(0, n, (len(maxima[rows]), n))
            dev = np.abs(centered[ix].mean(1))
            maxima[rows] = np.maximum(maxima[rows], dev.max(1))
    return float(np.quantile(maxima, .95, method='higher'))


def main(request, output):
    params = json.loads(request.read_text(encoding='utf-8-sig'))['parameters']
    path = Path(__file__).with_name('channels.npz')
    with np.load(path, allow_pickle=False) as d:
        train = channel(d['labels'], d['votes'])
    rules, ties = fit(train, params['slack'])
    names = ['A', 'AR', 'J', 'R']
    frozen = {k: dict(mask=rules[k][0], q=rules[k][1].tolist(), decoder=rules[k][2].tolist(),
                      training_accuracy=rules[k][3]) for k in names}
    save(output.parent / 'rules.json', frozen)
    with np.load(path, allow_pickle=False) as d:
        m = np.concatenate([d['m'], d['u']], axis=1)
        h = np.concatenate([d['h'], d['v']], axis=1)
    assert m.shape == (10, 1000) and h.shape == (10, 1000, 10)
    p = channel(m, h)
    y = np.arange(10)[:, None]
    raw = (m != y).astype(float)
    results, errors = {}, {}
    for k in names:
        mask, q, rule, _ = rules[k]
        rec = score(p, mask, q, rule)
        rates = np.array([rec['rate'+str(i)] for i in range(10)])
        b = h @ BITS[mask-1]
        paid = (1.-b)*rule[10+2*m, y] + b*rule[11+2*m, y]
        e = 1.-(1.-rates[m])*rule[m, y]-rates[m]*paid
        assert abs(rates[m].mean()-.5) < 1e-10
        assert np.max(abs(e.mean(1)-[rec['error'+str(i)] for i in range(10)])) < 1e-10
        results[k] = dict(mask=mask, worst=rec['worst'], macro=rec['mean'], budget=rec['cost'],
                          pre_budget=rec['unadjusted_cost'], class_errors=e.mean(1).tolist())
        errors[k] = e
    paired = [errors['AR']-errors['A'], errors['R']-errors['J'], errors['A']-raw]
    radius = bands([*errors.values(), *paired], params['seed'], params['draws'])
    metrics = {}
    for (first, second, key), diff in zip([('AR','A','adaptive'), ('R','J','fixed')], paired):
        gain = results[first]['worst'] - results[second]['worst']
        by_class = diff.mean(1)
        metrics['reverse_'+key] = gain
        metrics['reverse_'+key+'_lo'] = max(gain-2*radius, by_class.min()-radius)
        metrics['reverse_'+key+'_hi'] = min(gain+2*radius, by_class.max()+radius)
    metrics['reverse_mean_change'] = float(paired[2].mean())
    metrics['reverse_pass'] = int(metrics['reverse_mean_change'] <= params['slack']+1e-8)
    save(output, dict(metrics=metrics, details=dict(
        rows=results, raw_macro=raw.mean(), raw_worst=raw.mean(1).max(), ties=ties,
        same_adaptive_rule=frozen['A'] == frozen['AR'], radius=radius,
        limits='Conditional on this fit, recorded histograms and observed unlabeled queue adjustment. '
               'Pointwise guard. Reused archives. The band does not account for training or research selection. '
               'Identical learned policies imply zero difference for these rules, not general equivalence.')))


if __name__ == '__main__':
    main(*map(Path, sys.argv[1:]))
