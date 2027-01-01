"""Exhaustive development-only LPs for a one-bit question with a review budget."""
import os
for key in ('OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'OMP_NUM_THREADS'):
    os.environ[key] = '1'

from concurrent.futures import ProcessPoolExecutor
import csv
import json
from pathlib import Path
import sys

import highspy
import numpy as np
from scipy.sparse import csc_matrix

BITS = (np.arange(1, 512)[:, None] >> np.arange(10)) & 1
TIE = 1e-8
EPS = 5e-9


def channel(m, h):
    return np.einsum('yim,yih->ymh', np.eye(10)[m], h) / m.shape[1]


class Program:
    """Rows of a rule carry unconditional action mass given the machine prediction.

    For adaptive review they sum to 1-q[m] for the free row and q[m] for
    each of the two bit rows. This avoids products of decision variables.
    """
    def __init__(self, n, floor, adaptive=False, separate=False, weights=None):
        self.n = n
        self.adaptive = adaptive
        self.separate = separate
        self.floor = floor
        self.width = 10*n
        self.size = self.width + (10 if adaptive else 0) + 1
        rows = n + 11 + int(adaptive) + 20*int(separate)
        a = self.mat = np.zeros((rows, self.size))
        lo = self.lo = np.zeros(rows)
        hi = self.hi = np.full(rows, np.inf)
        a[:n, :self.width] = np.kron(np.eye(n), np.ones(10))
        if adaptive:
            a[:10, -11:-1] = np.eye(10)
            a[10:n, -11:-1] = -np.repeat(np.eye(10), 2, axis=0)
            lo[:10] = hi[:10] = 1.
            hi[10:n] = 0.
            a[-1, -11:-1] = weights
            lo[-1] = hi[-1] = .5
        else:
            lo[:n] = hi[:n] = .5 if n == 30 else 1.
        a[n:n+10, -1] = -1.
        lo[n+10] = 10*floor
        self.cols = np.arange(self.width)
        self.rows = n + self.cols % 10
        self.objective = np.zeros(self.size)
        self.objective[-1] = -1
        self.lb = np.zeros(self.size)
        self.ub = np.full(self.size, np.inf)
        self.solver = highspy.Highs()
        for opt, val in [('output_flag', False), ('threads', 1), ('solver', 'simplex'),
                         ('presolve', 'off'), ('primal_feasibility_tolerance', 1e-9),
                         ('dual_feasibility_tolerance', 1e-9)]:
            self.solver.setOptionValue(opt, val)

    def solve(self, channels, bounds=None, refine=None):
        coeff = channels.T.ravel()
        n = self.n
        a = self.mat
        a[self.rows, self.cols] = coeff
        a[n+10, :self.width] = coeff
        if self.separate:
            a[self.rows[:100]+11, self.cols[:100]] = coeff[:100]
            a[self.rows[100:]+21, self.cols[100:]] = coeff[100:]
            self.lo[-20:-10] = .5*(bounds[0]-EPS)
            self.lo[-10:] = .5*(bounds[1]-EPS)
        obj = self.objective
        self.lb[-1] = 0.
        if refine is not None:
            self.lb[-1] = refine-EPS
            obj = -a[n+10]
        sparse = csc_matrix(a)
        solver = self.solver
        status = solver.passModel(self.size, len(a), sparse.nnz, 1, 1, 0., obj, self.lb,
                         self.ub, self.lo, self.hi, sparse.indptr, sparse.indices,
                         sparse.data, np.zeros(self.size, dtype=np.int32))
        if status == highspy.HighsStatus.kError:
            raise RuntimeError('Invalid model')
        solver.run()

        def valid(x):
            lhs = a @ x
            return (np.isfinite(x).all() and
                    min((lhs-self.lo).min(), (self.hi-lhs).min(), (x-self.lb).min()) >= -1e-8)

        x = np.array(solver.getSolution().col_value)
        if solver.getModelStatus() != highspy.HighsModelStatus.kOptimal or not valid(x):
            # Near-degenerate bases can pass the scaled simplex checks while
            # failing the original constraints. Re-solve the identical LP.
            from scipy.optimize import linprog
            eq = self.lo == self.hi
            for algorithm in ('highs-ipm', 'highs-ds'):
                trial = linprog(obj, -a[~eq], -self.lo[~eq], a[eq], self.lo[eq],
                                np.column_stack((self.lb, self.ub)), method=algorithm,
                                options=dict(primal_feasibility_tolerance=1e-10,
                                             dual_feasibility_tolerance=1e-10,
                                             ipm_optimality_tolerance=1e-11))
                if trial.success and valid(trial.x):
                    x = trial.x
                    break
            else:
                raise ArithmeticError('Infeasible LP solution')
        if refine is None:
            return x[-1]
        return x[:self.width].reshape(n, 10)


def fit(p, slack=.01, bits=BITS):
    f = p.sum(2)
    floor = np.trace(f)/10 - slack
    free = Program(10, floor).solve(f)
    paid = Program(20, floor)
    separate = Program(30, floor, separate=True)
    fixed = Program(30, floor)
    adaptive = Program(30, floor, adaptive=True, weights=f.mean(0))
    grid = np.empty((len(bits), 4))
    channels = []
    for i, bit in enumerate(bits):
        b = (p @ np.eye(2)[bit]).reshape(10, 20)
        ab = np.column_stack((f, b))
        channels.append(ab)
        full = paid.solve(b)
        s = separate.solve(ab, (free, full))
        j = fixed.solve(ab)
        a = adaptive.solve(ab)
        if s > j+1e-7 or j > a+1e-7:
            raise ArithmeticError('Nested program bound')
        grid[i] = full, s, j, a

    def ties(col, pool=np.arange(len(bits))):
        vals = grid[pool, col]
        return pool[vals >= vals.max()-TIE]

    st, jt, at = ties(1), ties(2), ties(3)
    choices = dict(S=(st[0], 1), R=(ties(2, st)[0], 2), J=(jt[0], 2),
                   AR=(ties(3, st)[0], 3), AJ=(ties(3, jt)[0], 3), A=(at[0], 3))
    rules = {}
    for name, (i, col) in choices.items():
        model = (None, separate, fixed, adaptive)[col]
        mass = model.solve(channels[i], (free, grid[i, 0]), refine=grid[i, col])
        q = mass[10::2].sum(1).clip(0., 1.)
        denom = mass.clip(0.).sum(1)
        assert np.max(abs(denom - np.r_[1.-q, np.repeat(q, 2)])) < 1e-7
        fallback = np.vstack((np.eye(10), np.repeat(np.eye(10), 2, axis=0)))
        rule = np.divide(mass.clip(0.), denom[:, None], out=fallback, where=denom[:, None] > 1e-8)
        assert np.allclose(rule.sum(1), 1.)
        rules[name] = (int(i+1), q, rule, float(grid[i, col]))
    return rules, [len(st), len(jt), len(at)]


def score(p, mask, q, rule):
    f = p.sum(2)
    weights = f.mean(0)
    use = weights @ q
    # Only the frequencies of predictions in the unlabeled queue drive rebalancing.
    if use > .5:
        adj = q*(.5/use)
    else:
        adj = 1.-(1.-q)*(.5/(1.-use))
    assert abs(weights @ adj-.5) < 1e-10
    b = (p @ np.eye(2)[BITS[mask-1]]).reshape(10, 20)

    def errors(rate):
        acc = (f*(1.-rate)) @ rule[:10] + (b*np.repeat(rate, 2)) @ rule[10:]
        assert np.max(abs(acc.sum(1)-1)) < 1e-9
        return 1.-np.diag(acc)

    e = errors(adj)
    pre = errors(q)
    return dict(worst=e.max(), mean=e.mean(), cost=weights @ adj, unadjusted_cost=use,
                unadjusted_worst=pre.max(), unadjusted_mean=pre.mean(),
                **{f'error{i}': val for i, val in enumerate(e)},
                **{f'rate{i}': val for i, val in enumerate(adj)})


def run_split(args):
    family, index, seed, path, slack = args
    rng = np.random.default_rng([seed, int(family == 'within'), index])
    rows = np.arange(10)[:, None]
    with np.load(path, allow_pickle=False) as d:
        m, h = d['labels'], d['votes']
        if family == 'within':
            perm = np.stack([rng.permutation(5000) for _ in range(10)])
            tr, te = perm[:, :2500], perm[:, 2500:]
            dev = channel(m[rows, tr], h[rows, tr])
            evaluations = dict(within=channel(m[rows, te], h[rows, te]))
        else:
            ix = rng.integers(0, 500, (10, 500))
            dev = channel(d['m'][rows, ix], d['h'][rows, ix])
            evaluations = dict(internal=channel(d['u'], d['v']), transfer=channel(m, h))
    rules, ties = fit(dev, slack)
    records = []
    for cohort, p in dict(development=dev, **evaluations).items():
        raw = 1.-np.diag(p.sum(2))
        for name, (mask, q, rule, target) in rules.items():
            outcome = score(p, mask, q, rule)
            if cohort == 'development':
                assert abs(1.-outcome['worst']-target) < 2e-7
                assert outcome['mean'] <= raw.mean()+slack+2e-7
                assert abs(outcome['unadjusted_cost']-.5) < 2e-7
            records.append(dict(family=family, split=index, cohort=cohort, method=name,
                                mask=mask, s_ties=ties[0], j_ties=ties[1], a_ties=ties[2],
                                raw_mean=raw.mean(), raw_worst=raw.max(),
                                passes=int(outcome['mean'] <= raw.mean()+slack+1e-8), **outcome))
    return records


def summarize(records):
    metrics, details = {}, {}
    for cohort in ('internal', 'transfer', 'within'):
        rows = [r for r in records if r['cohort'] == cohort]
        def vec(method, name):
            return np.array([float(r[name]) for r in rows if r['method'] == method])
        def stats(x):
            return [round(float(v), 7) for v in (x.mean(), *np.quantile(x, [.05, .5, .95]))]
        a = vec('A', 'worst')
        guard = vec('A', 'passes')
        fixed = vec('J', 'worst')-a
        refit = vec('AR', 'worst')-a
        for k, val in dict(versus_fixed=fixed.mean(), versus_refit=refit.mean(),
                           compliance=guard.mean(), robust=((guard > 0) & (fixed >= .01)
                           & (refit >= .01)).mean(), mean_change=(vec('A', 'mean')-
                           vec('A', 'raw_mean')).mean()).items():
            metrics[cohort+'_'+k] = float(val)
        summary = dict(fits=len(a), raw_mean=stats(vec('A', 'raw_mean')),
                       raw_worst=stats(vec('A', 'raw_worst')), policies={})
        for key in ('S', 'R', 'J', 'AR', 'AJ', 'A'):
            gain = vec(key, 'worst')-a
            summary['policies'][key] = dict(
                worst=stats(vec(key, 'worst')), macro=stats(vec(key, 'mean')),
                passes=int(sum(vec(key, 'passes'))), gain_of_A=stats(gain),
                wins_by_A=int((gain > 1e-8).sum()), masks=len(set(vec(key, 'mask'))),
                pre_budget=stats(vec(key, 'unadjusted_cost')))
        summary['mean_rates_A'] = [round(float(vec('A', 'rate'+str(i)).mean()), 5) for i in range(10)]
        details[cohort] = summary
    details['scope'] = ('Exploration on reused CIFAR data. Arrays give mean, p05, median, p95 across refits '
                        'except mean_rates_A by prediction. These ranges are not confidence intervals. '
                        'Positive gains favor A. Same fixed test sets for all development bootstraps. '
                        'Within splits overlap. The cap applies on development only. Expected costs equal '
                        'one half after rebalancing on unlabeled predictions. Replayed votes, no new humans.')
    details['solver'] = highspy.Highs().version()
    return dict(metrics=metrics, details=details)


def main(request, output):
    params = json.loads(request.read_text(encoding='utf-8-sig'))['parameters']
    jobs = [(family, i, params['seed'], Path(__file__).with_name('channels.npz'), params['slack'])
            for family in ('bootstrap', 'within') for i in range(params[family])]
    records = []
    with ProcessPoolExecutor(max_workers=params['workers']) as pool, \
            (output.parent / 'splits.csv').open('w', newline='', encoding='utf8') as stream:
        for j, batch in enumerate(pool.map(run_split, jobs), 1):
            if j == 1:
                writer = csv.DictWriter(stream, fieldnames=list(batch[0]), lineterminator='\n')
                writer.writeheader()
            records.extend(batch)
            writer.writerows(batch)
            stream.flush()
            if j % 10 == 0:
                print('Completed', j, 'of', len(jobs), 'refits', flush=True)
    output.write_text(json.dumps(summarize(records), allow_nan=False, indent=2)+'\n',
                      encoding='utf8', newline='\n')


if __name__ == '__main__':
    main(*map(Path, sys.argv[1:]))
