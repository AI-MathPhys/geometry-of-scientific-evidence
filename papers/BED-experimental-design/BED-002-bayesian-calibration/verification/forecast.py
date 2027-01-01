"""Evaluate a three-way identification forecast without access to the gap."""
import numpy as np
import pandas as pd
from pathlib import Path
from scipy.stats import norm
rng=np.random.default_rng(173409)
N=12000
gap=rng.uniform(-.4,.4,N)
B=rng.uniform(.05,.35,N)
bias=rng.uniform(-B,B)
noise=rng.normal(size=(N,100))*.1
cheap=gap[:,None]+bias[:,None]+noise
def forecast(obs,bound):
    n=obs.shape[1]
    rad=.1*norm.isf(.025)/np.sqrt(n)
    margin=np.abs(obs.mean(1))+.05-bound
    return np.where((bound<=.05)|(margin>=rad),1,np.where(margin< -rad,-1,0))
truth=np.where(np.abs(gap+bias)+.05>=B,1,-1)
rows=[]
for n in (4,25,100):
    for rule,b in [('bound',B),('ignore',0.)]:
        guess=forecast(cheap[:,:n],b)
        for value in (1,-1):
            mask=truth==value
            rows.append([rule,n,value,mask.sum(),(guess[mask]==1).sum(),
                         (guess[mask]==-1).sum(),(guess[mask]==0).sum()])
        print(rule,n,'decisive',np.mean(guess!=0),'errors',np.mean(guess*truth<0))
pd.DataFrame(rows,columns='rule n truth count sufficient necessary uncertain'.split()).to_csv(
    Path(__file__).with_suffix('.csv'),index=False,lineterminator='\n')
