"""Check the saved records without downloading any image, annotation or model file."""
from pathlib import Path
import csv
import hashlib
import json
import math

ROOT = Path(__file__).resolve().parent


def read(name):
    return json.loads((ROOT / name).read_text(encoding='utf8'))


def digest(name):
    return hashlib.sha256((ROOT / name).read_bytes()).hexdigest()


def close(x, y):
    assert math.isclose(x, y, abs_tol=1e-10), (x, y)


def check():
    freeze = read('run/freeze.json')
    for name in ('analysis.py', 'predict.py', 'solver.py', 'protocol.md'):
        assert digest(name) == freeze[name], name
    for name in ('clip.csv', 'grid.csv', 'decoders.json', 'development.json'):
        assert digest('run/'+name) == freeze[name], name
    for name,n in [('run/clip.csv',10000),('transfer/clip.csv',50000)]:
        values = (ROOT/name).read_text().splitlines()
        assert values[0]=='prediction' and len(values)==n+1
        assert set(values[1:])==set('0123456789')
    grid = list(csv.DictReader((ROOT/'run/grid.csv').read_text().splitlines()))
    assert [int(row['mask']) for row in grid]==list(range(1,512))
    rules = read('run/decoders.json')
    for key,field in [('J','joint_acc'),('S','separate_acc')]:
        best = max(float(row[field]) for row in grid)
        winners = [int(row['mask']) for row in grid if float(row[field])>=best-1e-8]
        assert winners==[rules[key]['mask']]
    assert rules['R']['mask']==rules['S']['mask']!=rules['J']['mask']
    for rule in rules.values():
        for row in rule['a']+rule['b']:
            assert len(row)==10 and min(row)>=-1e-8
            assert abs(sum(row)-1)<1e-8
    internal = read('run/heldout.json')
    transfer = read('transfer/results.json')
    assert internal['freeze']==transfer['questions_and_decoders']==digest('run/freeze.json')
    for name in ('transfer.py','predict_transfer.py','transfer.md','clip.csv'):
        assert digest('transfer/'+name if name=='clip.csv' else name)==transfer['hashes'][name]
    for data,passed in [(internal,False),(transfer,True)]:
        for r in data['errors'].values():
            assert len(r['classes'])==10
            close(max(r['classes']),r['worst'])
            close(sum(r['classes'])/10,r['macro'])
        for key,row in data['contrasts'].items():
            alt = data['errors'][key[0]]
            joint = data['errors']['J']
            d = [x-y for x,y in zip(alt['classes'],joint['classes'])]
            r = data['band_radius']
            g = alt['worst']-joint['worst']
            close(row['gain'],g)
            close(row['bounds'][0],max(g-2*r,min(d)-r))
            close(row['bounds'][1],min(g+2*r,max(d)+r))
            assert (row['bounds'][0]>0)==passed
    assert read('transfer/overlap.json')['unique_transfer_images']==50000
    assert read('run/audit.json')['max_grid_error']<3e-13
    b = read('run/stability.json')['bootstrap']
    assert len(b)==24 and sum(row['chosen']['J']==448 for row in b)==1
    cap = read('run/cap.json')
    assert all(row['mean']<=cap['development_ceiling']+1e-8 for row in cap['development'].values())
    print('Frozen records, selectors, rates, intervals and exploratory summaries verified.')


if __name__=='__main__':
    check()
