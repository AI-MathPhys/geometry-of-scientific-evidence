"""Descriptive paired contrasts. No refitting, model selection or significance test."""
from collections import defaultdict
import csv
import json
from pathlib import Path

import numpy as np

RUN = Path(__file__).resolve().parent / 'run'


def diagnostics():
    groups = defaultdict(lambda: defaultdict(dict))
    with (RUN / 'splits.csv').open(encoding='utf8') as f:
        for row in csv.DictReader(f):
            if row['cohort'] != 'development':
                groups[row['cohort']][int(row['split'])][row['method']] = row
    summary = {}
    for name, splits in groups.items():
        def vector(k, field):
            return np.array([float(rows[k][field]) for rows in splits.values()])
        def gain(k, j, field='worst'):
            return vector(k, field)-vector(j, field)
        advantage = gain('AR', 'A')
        different = gain('AR', 'A', 'mask') != 0
        pass_a = vector('A', 'passes') == 1
        margins = (advantage >= .01) & (gain('J', 'A') >= .01)
        assert max(abs(advantage[~different]), default=0) < 1e-9
        summary[name] = dict(
            pairs=len(splits), different_masks=int(different.sum()),
            conditional_gain_different_masks=advantage[different].mean(),
            mean_gain_routing_same_question=gain('R', 'AR').mean(),
            mean_gain_routing_joint_fixed_question=gain('J', 'AJ').mean(),
            mean_gain_question_choice=advantage.mean(),
            no_rebalance_gain_question_choice=gain('AR', 'A', 'unadjusted_worst').mean(),
            mean_gain_vs_fixed=gain('J', 'A').mean(),
            no_rebalance_gain_vs_fixed=gain('J', 'A', 'unadjusted_worst').mean(),
            cost_before_rebalancing_range=[vector('A','unadjusted_cost').min(),
                                           vector('A','unadjusted_cost').max()],
            passes=int(pass_a.sum()), beats_both_by_one_point=int(margins.sum()),
            passes_and_beats_both_by_one_point=int((pass_a & margins).sum()))
    return summary


if __name__ == '__main__':
    print(json.dumps(diagnostics(), allow_nan=False, indent=2))
