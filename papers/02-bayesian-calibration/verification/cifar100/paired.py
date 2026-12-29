"""Independent check of round 1 predictions and descriptive conditional paired uncertainty."""
import json
import hashlib
from pathlib import Path
import sys
import numpy as np
from scipy.stats import spearmanr

HERE = Path(__file__).resolve().parent
NAMES = ['a', 'ar', 'j', 'r', 's', 'aj', 'full_a']
DRAWS = 10000
SEED = 20270103


def read(file):
    return json.loads(file.read_text(encoding='utf8'))


def policy_error(policy, y, machine, human):
    k0, k1 = np.array(policy['k0']), np.array(policy['k1'])
    for rule in (k0, k1):
        assert abs(rule.sum(-1)-1).max() < 1e-7 and rule.min() >= -1e-7
    rate = np.array(policy['q'])[machine]
    mass = rate.mean()
    if mass > .5:
        rate *= .5/mass
    else:
        rate += (1-rate)*((.5-mass)/(1-mass))
    assert abs(rate.mean()-.5) < 1e-10
    answer = human if policy['mask'] is None else (policy['mask'] >> human) & 1
    wrong0 = 1.-k0[machine, y]
    wrong1 = 1.-k1[machine, answer, y]
    return wrong0 + rate*(wrong1-wrong0)


def assess(table_path, state, rows):
    meta = read(HERE / 'inputs.json')
    assert hashlib.sha256(table_path.read_bytes()).hexdigest() == meta['data']
    data = np.array(read(table_path), dtype=int)
    test = data[data[:, 0] == 1]
    tasks = list(meta['tasks'])
    obs = {r['group']:r for r in rows}
    rng = np.random.default_rng(SEED)
    gains, boot, groups = [], [], []
    for g in range(20):
        y, m, h = test[test[:, 1] == g, 2:].T
        assert np.all(np.bincount(y) == 245)
        policy = state['groups'][str(g)]['policies']
        risks = np.column_stack([policy_error(policy[k], y, m, h) for k in NAMES]+[m != y])
        means = np.stack([risks[y == i].mean(0) for i in range(5)])
        worst = means.max(0)
        macro = means.mean(0)
        measured = dict(gain_ar_a=worst[1]-worst[0], gain_j_a=worst[2]-worst[0],
                        gain_r_j=worst[3]-worst[2], gain_s_a=worst[4]-worst[0],
                        gain_aj_a=worst[5]-worst[0], worst_full_a=worst[6],
                        worst_raw=worst[7], worst_a=worst[0], macro_delta_a=macro[0]-macro[7])
        for i,k in enumerate(['a','ar','j']):
            measured['macro_viol_'+k] = max(0., macro[i]-macro[7]-.01)
        assert all(abs(obs[g][key]-v) < 1e-8 for key,v in measured.items()), tasks[g]
        groups.append(dict(task=tasks[g], masks={k:policy[k]['mask'] for k in NAMES[:-1]},
                           worst=dict(zip(NAMES+['raw'], worst.tolist())),
                           macro=dict(zip(NAMES+['raw'], macro.tolist()))))
        # Draw the same image multiplicities for all three policies, stratified by true class.
        # Counts of identical loss vectors give the exact image-resampling distribution.
        rep = np.zeros((DRAWS, 3))
        for label in range(5):
            v, count = np.unique(risks[y == label,:3], axis=0, return_counts=True)
            weights = rng.multinomial(245, count/245, size=DRAWS)
            rep = np.maximum(rep, weights @ v / 245)
        boot.append(rep[:, 1:]-rep[:, :1])
        gains.append(worst[1:3]-worst[0])
    point = np.mean(gains, axis=0)
    deviation = np.mean(boot,axis=0)-point
    radius = np.quantile(abs(deviation).max(1),.95,method='higher')
    direction = np.array([row['dev_pred_adv'] for row in rows], dtype=bool)
    gain = np.array([row['gain_ar_a'] for row in rows])
    development = [row['dev_gap_ar_a'] for row in rows]
    rho = float(spearmanr(development, gain).statistic)
    return dict(scope='Descriptive conditional image bootstrap over a fixed set of 20 tasks. '
               'Policies and unlabeled rate adjustments are fixed. No training uncertainty or new task sampling. '
               'Nonsmooth worst-class risks can distort coverage. Treat intervals as sensitivity only.',
               seed=SEED, draws=DRAWS, metrics_checked=20*len(measured),
               mean_gains=dict(zip(['ar_minus_a','j_minus_a'],point.tolist())),
               simultaneous_95_radius=radius, intervals=np.column_stack((point-radius,point+radius)).tolist(),
               forecast_positives=int(direction.sum()),
               gain_flagged=float(gain[direction].mean()) if direction.any() else None,
               gain_unflagged=float(gain[~direction].mean()) if (~direction).any() else None,
               rank_correlation=rho if np.isfinite(rho) else None, groups=groups)


if __name__ == '__main__':
    folder = HERE/'round-1'
    result = assess(Path(sys.argv[1]),read(folder/'state.json')['state'],read(folder/'rows.json'))
    print(json.dumps(result, allow_nan=False, indent=2))
