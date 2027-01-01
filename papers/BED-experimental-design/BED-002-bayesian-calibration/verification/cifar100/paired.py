"""Independent check of both fits and descriptive conditional paired uncertainty."""
import json
import hashlib
from pathlib import Path
import argparse
import numpy as np
from scipy.stats import spearmanr

HERE = Path(__file__).resolve().parent
NAMES = ['a', 'ar', 'j', 'r', 's', 'aj', 'full_a']
SCARCE = ['A_25', 'AR_25', 'J_25', 'R_25', 'A_50', 'AR_50']
DRAWS = 10000
SEED = 20270103


def read(file):
    return json.loads(file.read_text(encoding='utf8'))


def policy_error(policy, y, machine, human):
    k0, k1 = np.array(policy['k0']), np.array(policy['k1'])
    for rule in (k0, k1):
        assert abs(rule.sum(-1)-1).max() < 1e-7 and rule.min() >= -1e-7
    rate = np.array(policy['q'])[machine]
    budget = policy.get('budget', .5)
    assert 0 <= rate.min() <= rate.max() <= 1
    mass = rate.mean()
    if mass > budget:
        rate *= budget/mass
    else:
        rate += (1-rate)*((budget-mass)/(1-mass))
    assert abs(rate.mean()-budget) < 1e-10
    answer = human if policy['mask'] is None else (policy['mask'] >> human) & 1
    wrong0 = 1.-k0[machine, y]
    wrong1 = 1.-k1[machine, answer, y]
    return wrong0 + rate*(wrong1-wrong0)


def assess(table_path, state, rows, scarce=False):
    names = SCARCE if scarce else NAMES
    suffix = '_25' if scarce else ''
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
        if scarce:
            for key in names:
                assert policy[key]['budget'] == int(key[-2:])/100
                if key in ['J_25','R_25']:
                    assert np.allclose(policy[key]['q'], .25, atol=1e-8, rtol=0)
        risks = np.column_stack([policy_error(policy[k], y, m, h) for k in names]+[m != y])
        means = np.stack([risks[y == i].mean(0) for i in range(5)])
        worst = means.max(0)
        macro = means.mean(0)
        measured = dict(gain_ar_a=worst[1]-worst[0], gain_j_a=worst[2]-worst[0],
                        gain_r_j=worst[3]-worst[2], worst_a=worst[0], macro_delta_a=macro[0]-macro[-1])
        for i,k in enumerate(['a','ar'] if scarce else ['a','ar','j']):
            measured['macro_viol_'+k] = max(0., macro[i]-macro[-1]-.01)
        measured = {k+suffix:v for k,v in measured.items()}
        measured['worst_raw'] = worst[-1]
        if scarce:
            measured['gain_ar_a_50'] = worst[5]-worst[4]
        else:
            measured.update(gain_s_a=worst[4]-worst[0], gain_aj_a=worst[5]-worst[0], worst_full_a=worst[6])
        assert all(abs(obs[g][key]-v) < 1e-8 for key,v in measured.items()), tasks[g]
        groups.append(dict(task=tasks[g], masks={k:policy[k]['mask'] for k in names if policy[k]['mask'] is not None},
                           worst=dict(zip(names+['raw'], worst.tolist())),
                           macro=dict(zip(names+['raw'], macro.tolist()))))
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
    direction = np.array([obs[g]['dev_pred_adv'] for g in range(20)], dtype=bool)
    gain = np.array([row['gain_ar_a'+suffix] for row in rows])
    development = [row['dev_gap_ar_a'+suffix] for row in rows]
    rho = float(spearmanr(development, gain).statistic) if np.ptp(gain) and np.ptp(development) else np.nan
    extra = {}
    if scarce and direction.any() and not direction.all():
        # Compare both rivals inside and outside the development-selected set.
        # Pair all image weights. Include the between-set comparisons in the family.
        def compare(values):
            high = values[direction].mean(0)
            low = values[~direction].mean(0)
            return np.concatenate([high, low, high-low], axis=-1)
        contrasts = compare(np.asarray(gains))
        residual = compare(np.asarray(boot)) - contrasts
        common = np.quantile(abs(residual).max(1), .95, method='higher')
        extra['strata'] = dict(order=['flagged_ar','flagged_j','other_ar','other_j','interaction_ar',
                                      'interaction_j'], estimates=contrasts.tolist(),
                               simultaneous_95_radius=float(common),
                               intervals=np.column_stack((contrasts-common, contrasts+common)).tolist())
    return dict(scope='Descriptive conditional image bootstrap over a fixed set of 20 tasks. '
               'Policies and unlabeled rate adjustments are fixed. No training uncertainty or new task sampling. '
               'Nonsmooth worst-class risks can distort coverage. Treat intervals as sensitivity only.',
               seed=SEED, draws=DRAWS, metrics_checked=20*len(measured),
               mean_gains=dict(zip(['ar_minus_a','j_minus_a'],point.tolist())),
               simultaneous_95_radius=radius, intervals=np.column_stack((point-radius,point+radius)).tolist(),
               forecast_positives=int(direction.sum()),
               gain_flagged=float(gain[direction].mean()) if direction.any() else None,
               gain_unflagged=float(gain[~direction].mean()) if (~direction).any() else None,
               rank_correlation=rho if np.isfinite(rho) else None, groups=groups, **extra)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('table', type=Path)
    parser.add_argument('--round', type=int, choices=[1,2], default=1)
    args = parser.parse_args()
    folder = HERE/f'round-{args.round}'
    result = assess(args.table,read(folder/'state.json')['state'],read(folder/'rows.json'), args.round == 2)
    print(json.dumps(result, allow_nan=False, indent=2))
