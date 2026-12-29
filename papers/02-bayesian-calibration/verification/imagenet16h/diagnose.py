"""Independent integration of the two sets of fitted policies without running their code."""
import numpy as np


def losses(policy, records, confidence=False, test=False):
    y,m,h,c = records[:,1:5].T.astype(int)
    idx = 2*m+c if confidence else m
    a = np.asarray(policy['pi_free' if confidence else 'k0'])
    b = np.asarray(policy['pi_paid' if confidence else 'k1'])
    for k in (a,b):
        assert abs(k.sum(-1)-1).max()<1e-6 and k.min()>=-1e-8
    route = np.asarray(policy['q'])[idx]
    rate = route.mean()
    assert route.min()>=-1e-7 and route.max()<=1+1e-7
    if test:
        if rate>.25:
            route = route*.25/rate
        else:
            route = route+(1-route)*(.25-rate)/(1-rate)
    assert abs(route.mean()-.25) < 1e-7
    bit = (policy['mask'] >> h) & 1
    return 1-(1-route)*a[idx,y]-route*b[idx,bit,y]


def check(table, original, extended, rows1, rows2):
    dev,test = map(np.asarray,table)
    rows1 = {r['group']:r for r in rows1}
    rows2 = {r['group']:r for r in rows2}
    result = []
    for g in range(60):
        d = dev[dev[:,0]==g]
        e = test[test[:,0]==g]
        assert all(np.bincount(d[:,1].astype(int))==37)
        assert all(np.bincount(e[:,1].astype(int))==228)
        policies = original['groups'][str(g)]['policies']
        new = extended['groups'][str(g)]
        old_rules = [policies[k] for k in ('A_25','AR_25','J_25')]
        new_rules = [new[k] for k in ('policy_a','policy_ar','policy_j')]
        # Reconstruct the training diagnostic before the evaluation checks.
        train = np.stack([losses(v,d) for v in old_rules],axis=1)
        worst = np.stack([train[d[:,1]==i].mean(0) for i in range(5)]).max(0)
        ar,j = worst[1:] - worst[0]
        assert abs(ar-rows1[g]['dev_gap_ar_a_25']) < 1e-7
        diff = train[:,1]-train[:,0]
        se = max(diff[d[:,1]==i].std(ddof=1)/np.sqrt(37) for i in range(5))
        ratio = ar/max(se,.0001)
        result.append(dict(group=g, ar=float(ar), j=float(j), se=float(se), ratio=float(ratio)))
        for rich,rules,row,keys in [
            (False,old_rules,rows1[g],('gain_ar_a_25','gain_j_a_25','macro_delta_a_25','worst_a_25')),
            (True,new_rules,rows2[g],('gain_ar','gain_j','macro_change','worst_a'))]:
            risk = np.stack([losses(v,e,rich,True) for v in rules],axis=1)
            w = np.stack([risk[e[:,1]==i].mean(0) for i in range(5)]).max(0)
            items = (w[1]-w[0],w[2]-w[0],risk[:,0].mean()-(e[:,1]!=e[:,2]).mean(),w[0])
            for key, value in zip(keys,items):
                assert abs(row[key]-value)<1e-7, (g,key,row[key],value)
    return result
