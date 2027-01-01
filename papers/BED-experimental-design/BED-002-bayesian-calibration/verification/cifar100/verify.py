"""Verify saved group outputs with stdlib, optionally rerun in the offline guest."""
import argparse
import hashlib
import json
import math
from pathlib import Path

HERE = Path(__file__).resolve().parent


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_text(encoding='utf8'))


def encoded(obj):
    return hashlib.sha256(json.dumps(obj, sort_keys=True).encode()).hexdigest()


def verify(folder, table=None):
    receipt = read(folder/'receipt.json')
    for name, digest in receipt['files'].items():
        assert Path(name).name == name and sha(folder/name) == digest, name
    freeze = read(folder/'freeze.json')
    state = read(folder/'state.json')
    result = read(folder/'result.json')
    rows = read(folder/'rows.json')
    assert freeze['fit_hash'] == encoded(state)
    assert freeze['audit_hash'] == encoded(read(folder/'audit.json'))
    assert freeze['source_hash'] == sha(folder/'experiment.py')
    assert result['raw_sha256'] == sha(folder/'rows.json')
    assert result['freeze_sha256'] == sha(folder/'freeze.json')
    assert state['seed'] == freeze['seed'] and state['ok'] and read(folder/'audit.json')['pass']
    assert len(rows) == 20 and {r['group'] for r in rows} == set(range(20))
    metrics = result['result']['metrics']
    assert metrics.keys() == freeze['design']['metrics'].keys()
    for k, mean in metrics.items():
        assert all(math.isfinite(r[k]) for r in rows)
        assert math.fsum(r[k] for r in rows)/len(rows) == mean
    panel = read(folder/'panel.json')
    assert set(panel) == {'theory', 'novelty', 'empirical'}
    assert all(set(lens) == {'astra', 'neon', 'fable'} for lens in panel.values())
    if freeze['design']['study'] == 'cond_lottery_boundary':
        decision = read(folder/'selection.json')
        assert set(decision['votes']) == {'astra','neon','fable'}
        assert decision['selected']['action']=='CONTINUE'
        other = {r['group']:r for r in read(HERE/'lottery.json')}
        assert len(other)==20
        for row in rows:
            test = other[row['group']]
            assert test['frozen_cross'] == test['checked_cross'] == bool(row['dev_cross'])
            for k in ('125','375'):
                dev = test['development'][k]
                assert abs(dev['d']-row['dev_d_'+k]) < 1e-6
                assert dev['gap'] <= dev['dilution_bound']+1e-8
            assert state['state']['groups'][str(row['group'])]['budgets']['0.125']['C']['copy_from']=='L'
        cross = [r for r in rows if r['dev_cross']]
        assert len(cross)==18 and sum(r['gain_l_c_375']>0 for r in cross)==15
        assert sum(max(r['macro_delta_c_125'],r['macro_delta_c_375'])<=.01 for r in cross)==13
        assert sum(min(r['gain_l_c_375'],r['gain_a_c_375'],r['gain_ar_c_375'])>=.01
                   and max(r['macro_delta_c_125'],r['macro_delta_c_375'])<=.01 for r in cross)==2
    print(folder.name, len(rows), 'tasks,', len(metrics), 'measurements checked')
    if table is None:
        return
    from pwo import python_guest
    assert sha(table) == read(HERE/'inputs.json')['data']
    data = read(table)
    split = [[r[1:] for r in data if r[0] == i] for i in [0, 1]]
    assert encoded(split) == freeze['data_hash']
    source = (folder/'experiment.py').read_text(encoding='utf8')
    fit = python_guest.execute(source, 'fit', split[0], seed=freeze['seed'], seconds=300)
    assert fit == state['state']
    assert rows == python_guest.execute(source, 'score', split[1], state=fit)
    print('Guest replay matched every fitted parameter and group record.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--table', type=Path)
    args = parser.parse_args()
    meta = read(HERE/'inputs.json')
    assert sha(HERE/'clip.csv') == meta['predictions']
    assert meta['data'] == read(HERE/'python-study.json')['data_sha256']
    folders = sorted(HERE.glob('round-*'))
    assert folders
    for directory in folders:
        verify(directory, args.table)
    from stability import describe
    assessment = read(HERE/'assessment.json')
    for name in ('paired-2.json','stability.json','resplit.json'):
        assert sha(HERE/name) == assessment['inputs'][name]
    assert describe(HERE/'resplit.json') == read(HERE/'stability.json')
    assert set(assessment['assessments']) == {'novelty', 'theory', 'empirical'}
    for lens in assessment['assessments'].values():
        assert set(lens) == {'astra','neon','fable'}
    print('Verified 20 refits and the inputs to the three-model assessment.')
