"""Replay both frozen decisions offline. Only the guest executes generated Python."""
import argparse
import hashlib
import json
from pathlib import Path

from pwo import python_guest

HERE = Path(__file__).resolve().parent
BASE = HERE.parent/'cifar100/round-2'


def read(path):
    return json.loads(path.read_bytes())


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def encoded(value):
    return hashlib.sha256(json.dumps(value,sort_keys=True).encode()).hexdigest()


def replay(data, archive, stage=False):
    spec = read(archive/'base-lock.json')
    assert digest(BASE/'experiment.py') == spec['policy']
    assert digest(HERE/'transfer.json') == spec['specification']
    for k,v in spec['files'].items():
        assert digest(data/k)==v
    table = read(data/'confidence-data.json')
    halves = [[r[:4] for r in rows] for rows in table]
    src = (BASE/'experiment.py').read_bytes().decode()
    state = python_guest.execute(src,'fit',halves[0],seed=spec['seed'],seconds=300)
    assert state == read(data/'base-state.json')
    rows = python_guest.execute(src,'score',halves[1],state=state)
    assert len(rows)==60
    if stage:
        assert data.resolve()==archive.resolve()
        assert rows==python_guest.execute(src,'score',halves[1],state=state)
        (data/'base-rows.json').write_bytes((json.dumps(rows,indent=2,allow_nan=False)+'\n').encode())
        print('Paired fits and evaluations matched across 60 settings.')
        return
    assert rows==read(archive/'base-rows.json')
    lock = read(archive/'freeze.json')
    assert digest(archive/'experiment.py')==lock['source_hash']
    assert lock['data_hash']==encoded(table) and lock['design']==read(HERE/'transfer.json')
    assert lock['audit_hash']==encoded(read(archive/'audit.json')) and read(archive/'audit.json')['pass']
    second=(archive/'experiment.py').read_bytes().decode()
    fit=python_guest.execute(second,'fit',table[0],seed=lock['seed'],seconds=300)
    assert lock['fit_hash']==encoded(dict(ok=True,seed=lock['seed'],state=fit))
    assert python_guest.execute(second,'score',table[1],state=fit)==read(archive/'rows.json')
    from diagnose import check
    diagnostics = check(table,state,fit,rows,read(archive/'rows.json'))
    saved = read(archive/'diagnostics.json')
    assert len(diagnostics)==len(saved) and all(
        abs(d[k]-s[k])<1e-9 for d,s in zip(diagnostics,saved) for k in d)
    print('Both frozen fits and all 120 outcome records matched.')


if __name__=='__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('data',type=Path)
    parser.add_argument('--archive',type=Path,default=HERE)
    parser.add_argument('--stage-base', action='store_true')
    args=parser.parse_args()
    replay(args.data,args.archive,args.stage_base)
