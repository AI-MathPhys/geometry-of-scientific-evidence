"""Cost crossover with a charged pilot. All policies see only past observations."""
from pathlib import Path
import numpy as np
import pandas as pd
from scipy.stats import norm
out=Path(__file__).resolve().parent
N,sigma,eps,delta,cap,pilot=4096,.10,.05,.05,1024,25
n=np.arange(1,cap+1)
r=sigma*norm.isf(delta/(4*n*(n+1)))/np.sqrt(n)
import sys
repeat="--repeat" in sys.argv
rng=np.random.default_rng(107923 if repeat else 9173)
s=rng.choice([-1,1],(N,1))
cheap=s*.1 + sigma*rng.normal(size=(N,cap)).cumsum(1)/n
ref=s*.1 + sigma*rng.normal(size=(N,cap//2)).cumsum(1)/n[:cap//2]
def hit(mean,width):
    ok=np.abs(mean)+eps>=width
    t=np.where(ok.any(1),ok.argmax(1)+1,cap+1)
    win=np.sign(mean[np.arange(N),np.minimum(t-1,mean.shape[1]-1)])
    return t,win
tr,yr=hit(ref,r[:cap//2])
u=np.abs(cheap[:,pilot-1])+eps
rows=[]
trials=pd.DataFrame(dict(trial=np.arange(N),sign=s[:,0],u=u,t_ref=tr,action_ref=yr))
for B in (.05,.10,.15,.30):
    tc,yc=hit(cheap,B+r)
    trials[f't_{B}']=tc
    trials[f'action_{B}']=yc
    for price in (2,8,9,10,14,15,16,32):
        switch=(tc>pilot)&((np.maximum(0,u-B)**2)*price<u**2)
        costs={"cheap":tc,"ref":price*tr,"pilot":np.where(switch,pilot+price*tr,tc)}
        choices={"cheap":yc,"ref":yr,"pilot":np.where(switch,yr,yc)}
        for name,t in costs.items():
            wrong=(choices[name]*s[:,0]<0)&(t<=cap)
            buy={"cheap":0.,"ref":1.,"pilot":switch.mean()}[name]
            cost=t.clip(max=cap)
            diff=cost-costs["ref"].clip(max=cap)
            dc=cost-costs["cheap"].clip(max=cap)
            rows.append([B,price,name,cost.mean(),(t<=cap).mean(),buy,wrong.sum(),
                         diff.mean(),1.96*diff.std(ddof=1)/np.sqrt(N),
                         dc.mean(),1.96*dc.std(ddof=1)/np.sqrt(N)])
f=pd.DataFrame(rows,columns="bias price rule cost completion buy wrong delta_ref halfwidth delta_cheap cheap_halfwidth".split())
f.to_csv(out/('price_repeat.csv' if repeat else 'price.csv'),index=False,float_format='%.9g',lineterminator='\n')
print(f[f.rule=='pilot'].round(4).to_string(index=False))
print(f.groupby(['bias','rule']).mean().round(4))
trials.to_csv(out/('trials_repeat.csv' if repeat else 'trials.csv'),index=False,lineterminator='\n')
