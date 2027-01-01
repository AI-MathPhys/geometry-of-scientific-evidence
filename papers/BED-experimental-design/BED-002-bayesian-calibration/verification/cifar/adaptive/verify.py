"""Validate saved aggregates against every policy and split. No model or network."""
from collections import defaultdict
import csv
from hashlib import sha256
import json
from pathlib import Path
import sys

import numpy as np
from experiment import summarize

HERE = Path(__file__).resolve().parent


def check_receipt(run, result, filenames):
    receipt = run / 'receipt.json'
    if not receipt.exists():
        return  # An independent local recomputation has no orchestrator receipt.
    record = json.loads(receipt.read_text())
    entry = record['output']
    assert record['sha256'] == sha256(json.dumps(entry, sort_keys=True).encode()).hexdigest()
    assert entry['result'] == result
    assert set(entry['files']) == set(filenames)
    for filename, digest in entry['files'].items():
        assert sha256((run / filename).read_bytes()).hexdigest() == digest
    panel = json.loads((run / 'panel.json').read_text(encoding='utf8'))
    assert panel['receipt'] == sha256(receipt.read_bytes()).hexdigest()
    for filename, digest in panel['source_hashes'].items():
        if filename.endswith('.py'):
            assert sha256((HERE / Path(filename).name).read_bytes()).hexdigest() == digest
    assert set(panel['votes']) == {'novelty', 'theory', 'empirical'}
    for votes in panel['votes'].values():
        assert set(votes) == {'astra', 'neon', 'fable'}
    for name in ['plan', 'review']:
        row = json.loads((run / (name+'.json')).read_text(encoding='utf8'))
        assert row['sha256'] == sha256(json.dumps(row['output'], sort_keys=True).encode()).hexdigest()


def verify_reverse(run):
    summary = json.loads((run / 'result.json').read_text())
    request = json.loads((run / 'request.json').read_text())
    spec = json.loads((HERE / 'registry.json').read_text())['studies']['reverse-transfer']
    assert request == dict(study='reverse-transfer', parameters=spec['parameters'])
    metrics = summary['metrics']
    assert set(metrics) == set(spec['metrics'])
    details = summary['details']
    rows = details['rows']
    frozen = json.loads((run / 'rules.json').read_text())
    assert set(frozen) == set(rows) == {'A', 'AR', 'J', 'R'}
    assert (frozen['A'] == frozen['AR']) == details['same_adaptive_rule']
    for name, row in rows.items():
        assert frozen[name]['mask'] == row['mask']
        assert abs(row['budget']-.5) < 1e-10
        assert abs(row['worst']-max(row['class_errors'])) < 1e-10
        assert abs(row['macro']-np.mean(row['class_errors'])) < 1e-10
        assert np.max(abs(np.sum(frozen[name]['decoder'], axis=1)-1)) < 1e-7
        assert all(0 <= x <= 1 for x in frozen[name]['q'])
    for x, y, key in [('AR','A','reverse_adaptive'), ('R','J','reverse_fixed')]:
        gap = rows[x]['worst']-rows[y]['worst']
        delta = np.subtract(rows[x]['class_errors'], rows[y]['class_errors'])
        r = details['radius']
        assert abs(metrics[key]-gap) < 1e-10
        assert abs(metrics[key+'_lo']-max(gap-2*r, delta.min()-r)) < 1e-10
        assert abs(metrics[key+'_hi']-min(gap+2*r, delta.max()+r)) < 1e-10
    change = rows['A']['macro']-details['raw_macro']
    assert abs(metrics['reverse_mean_change']-change) < 1e-10
    assert int(change <= spec['parameters']['slack']+1e-8) == metrics['reverse_pass']
    check_receipt(run, summary, ['request.json', 'result.json', 'rules.json'])
    print('Reverse-transfer policies, margins and projections verified.')


def verify(run):
    registry = json.loads((HERE / 'registry.json').read_text())['studies']['adaptive-review']
    request = json.loads((run / 'request.json').read_text())
    assert request == dict(study='adaptive-review', parameters=registry['parameters'])
    params = request['parameters']
    with (run / 'splits.csv').open(encoding='utf-8') as stream:
        rows = list(csv.DictReader(stream))
    groups = defaultdict(dict)
    for row in rows:
        key = (row['family'], int(row['split']), row['cohort'])
        method = row['method']
        assert method not in groups[key]
        groups[key][method] = row
        rate = [float(row[f'rate{i}']) for i in range(10)]
        e = [float(row[f'error{i}']) for i in range(10)]
        assert all(0 <= x <= 1 for x in rate+e)
        assert abs(float(row['mean'])-np.mean(e)) < 1e-10
        assert abs(float(row['worst'])-max(e)) < 1e-10
        assert abs(float(row['cost'])-.5) < 1e-10
        if method in ['S', 'R', 'J']:
            assert max(abs(v-.5) for v in rate) < 1e-7
        assert int(row['passes']) == (float(row['mean']) <= float(row['raw_mean'])+params['slack']+1e-8)
        assert 1 <= int(row['mask']) <= 511
    expected = {(family, i, cohort) for family, cohorts in
                [('bootstrap', ['development', 'internal', 'transfer']), ('within', ['development', 'within'])]
                for i in range(params[family]) for cohort in cohorts}
    assert set(groups) == expected
    for (family, i, cohort), block in groups.items():
        assert set(block) == {'S', 'R', 'J', 'AR', 'AJ', 'A'}
        assert len({(r['raw_mean'], r['raw_worst']) for r in block.values()}) == 1
        for method, r in block.items():
            assert r['mask'] == groups[family, i, 'development'][method]['mask']
        if cohort == 'development':
            assert all(int(r['passes']) == 1 for r in block.values())
            for x, y in [('A', 'AR'), ('A', 'AJ'), ('AJ', 'J'), ('J', 'R'), ('AR', 'R'), ('R', 'S')]:
                assert float(block[x]['worst']) <= float(block[y]['worst'])+1e-7
    result = json.loads((run / 'result.json').read_text())
    assert set(result['metrics']) == set(registry['metrics'])
    computed = summarize(rows)
    computed['details']['solver'] = result['details']['solver']
    assert computed == result
    check_receipt(run, result, ['request.json', 'result.json', 'splits.csv'])
    print(f'{len(groups)} paired evaluations and {len(rows)} policy records verified.')


if __name__ == '__main__':
    verify(Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / 'run')
    if len(sys.argv) == 1 and (HERE / 'reverse').exists():
        verify_reverse(HERE / 'reverse')
