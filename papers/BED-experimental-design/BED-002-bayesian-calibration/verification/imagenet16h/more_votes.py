"""Post hoc development-only check. Hold each original cap fixed and cluster by source image."""
import argparse
import json
from pathlib import Path
import numpy as np
from pwo import python_guest
from prepare import BASE, HERE, load, tables, sha
from diagnose import losses


def check(human,machine,work):
    lock=json.loads((HERE/'base-lock.json').read_bytes())
    assert sha(work/'confidence-data.json')==lock['files']['confidence-data.json']
    original=json.loads((work/'confidence-data.json').read_bytes())[0]
    groups, halves, _=tables(*load(human,machine),development=6)
    rows=halves[0]
    assert rows[::6]==[r[:4] for r in original]
    assert all(r[:3]==rows[i-i%6][:3] for i,r in enumerate(rows))
    assert len(rows)==60*185*6
    caps={g:slack for g,y,m,h,c,slack in original}
    assert all(0<=v<=.01 for v in caps.values()) and len(caps)==60
    src=BASE/'experiment.py'
    assert sha(src)==lock['policy']
    # An ordinary seeded row-level calibration split would put some responses
    # from the same image on both sides. Keep the original allowances fixed.
    code=src.read_bytes().decode()
    code+='\n_FIXED='+json.dumps([caps[i] for i in range(60)],allow_nan=False)
    code+='\ndef _compute_delta_cal(rows_g,y_classes,seed,g):\n    return _FIXED[g]\n'
    fit=python_guest.execute(code,'fit',rows,seed=lock['seed'],seconds=300)
    data=np.array(rows)
    diagnostics=[]
    for g in range(len(groups)):
        group=fit['groups'][str(g)]
        assert group['dev_metrics']['dev_delta_cal']==caps[g]
        rec=data[data[:,0]==g]
        y=rec[::6,1]
        augmented=np.column_stack([rec,np.zeros(len(rec))])
        risks=np.stack([losses(group['policies'][k],augmented).reshape(-1,6).mean(1)
                        for k in ('A_25','AR_25','J_25')],axis=1)
        worst=np.stack([risks[y==i].mean(0) for i in range(5)]).max(0)
        ar,j=worst[1:]-worst[0]
        assert abs(group['dev_metrics']['dev_gap_ar_a_25']-ar)<1e-7
        diff=risks[:,1]-risks[:,0]
        se=max(diff[y==i].std(ddof=1)/np.sqrt(37) for i in range(5))
        ratio=ar/max(se,.0001)
        # A one-point improvement over an optimum in the restricted set
        # implies the winning question is outside that set.
        diagnostics.append(dict(group=g,ar=float(ar),j=float(j),se=float(se),ratio=float(ratio),
                                flag=bool(min(ar,j)>=.01 and ratio>=1.5)))
    return diagnostics


if __name__=='__main__':
    p=argparse.ArgumentParser()
    for key in ['human','machine','work']:
        p.add_argument(key,type=Path)
    args=p.parse_args()
    print(json.dumps(check(args.human,args.machine,args.work),indent=2,allow_nan=False))
