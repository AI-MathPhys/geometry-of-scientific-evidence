"""Describe variation across overlapping training splits, with no independence assumption."""
import collections
import json
from pathlib import Path
import statistics
import sys

HERE = Path(__file__).resolve().parent


def describe(path):
    records = json.loads(path.read_text(encoding='utf8'))
    tasks = list(json.loads((HERE/'inputs.json').read_text(encoding='utf8'))['tasks'])
    assert [x['seed'] for x in records] == list(range(20270104, 20270124))
    assert len(set(x['split_sha256'] for x in records)) == len(records)
    by_task = collections.defaultdict(list)
    for x in records:
        assert len(x['rows']) == 20 and {r['group'] for r in x['rows']} == set(range(20))
        for row in x['rows']:
            by_task[tasks[row['group']]].append(row)
    def flagged(r):
        return r['dev_pred_adv'] == 1
    def stats(rows):
        if not rows:
            return dict(count=0)
        def mean(key):
            return statistics.mean(r[key] for r in rows)
        def guard(r):
            return r['macro_delta_a_25'] <= .01
        def hit(r):
            return min(r['gain_ar_a_25'],r['gain_j_a_25']) >= .01
        return dict(count=len(rows), AR=mean('gain_ar_a_25'), J=mean('gain_j_a_25'),
                    AR50=mean('gain_ar_a_50'), mean_error_change=mean('macro_delta_a_25'),
                    guard=sum(map(guard, rows)), both=sum(map(hit, rows)),
                    both_guard=sum(guard(r) and hit(r) for r in rows),
                    stronger_at_quarter=sum(r['gain_ar_a_25'] > r['gain_ar_a_50'] for r in rows))
    def split(rows):
        return dict(all=stats(rows), flagged=stats([r for r in rows if flagged(r)]),
                    others=stats([r for r in rows if not flagged(r)]))
    by_seed = [dict(seed=x['seed'],**split(x['rows'])) for x in records]
    paired = [s for s in by_seed if s['flagged']['count'] and s['others']['count']]
    ratios = [s['flagged']['AR']-s['others']['AR'] for s in paired]
    return dict(scope='Repeated splits on the same 20 tasks. Pooling counts each task-split once. '
                      'The same images recur. The counts and ranges are descriptive.',
                pooled=split([r for rows in by_task.values() for r in rows]),
                splits_with_both_strata=len(paired),
                splits_with_higher_flagged_gain=sum(d > 0 for d in ratios),
                splits_with_mean_both_guard=sum(min(s['flagged']['AR'],s['flagged']['J']) >= .01
                   and s['flagged']['mean_error_change'] <= .01 for s in paired),
                splits_with_three_or_more_flags=sum(s['flagged']['count'] >= 3 for s in by_seed),
                contrast_range=[min(ratios), max(ratios)] if ratios else [],
                by_task={name:split(rows) for name,rows in by_task.items()}, by_seed=by_seed)


if __name__ == '__main__':
    result = describe(Path(sys.argv[1]) if len(sys.argv)>1 else HERE/'resplit.json')
    print(json.dumps(result, allow_nan=False, indent=2))
