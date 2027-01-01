"""Build nested participant-disjoint prediction tables without fitting any review policy."""
from pathlib import Path
import os, json, hashlib, zipfile
for key in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[key]='1'
import numpy as np
from scipy.spatial.distance import cdist

HERE=Path(__file__).resolve().parent
ARCHIVE='f42ad7744ecf14151c9fa3a86dfb5b24de9d7cb7ffe956ef5de242983459c77e'
PEOPLE=set(range(1,9))
ACTS=(1,2,5,6,9)

def features(a):
    # The free device supplies orientation-invariant torso motion only.
    norm=np.linalg.norm(a[:,:3],axis=1)
    free=[np.mean(norm),np.std(norm),np.mean(abs(np.diff(norm))),np.ptp(norm)]
    # A separate node sends one bit computed locally from limb sensors.
    limbs=a.reshape(125,5,9)[:,1:,:6].reshape(125,-1)
    remote=np.concatenate([limbs.mean(0),limbs.std(0),np.mean(abs(np.diff(limbs,axis=0)),axis=0)])
    return free,remote

def classify(x,y,train,test):
    mu=x[train].mean(0)
    scale=np.maximum(x[train].std(0),1e-8)
    d=cdist((x[test]-mu)/scale,(x[train]-mu)/scale,'sqeuclidean')
    ix=np.argsort(d,axis=1,kind='stable')[:,:15]
    return np.eye(5)[y[train][ix]].sum(1).argmax(1)

def prepare(path):
    assert hashlib.sha256(path.read_bytes()).hexdigest()==ARCHIVE
    ids,labels,x,z=[],[],[],[]
    seen={}
    with zipfile.ZipFile(path) as arc:
        for subject in sorted(PEOPLE):
            for y,act in enumerate(ACTS):
                for i in range(1,61):
                    raw=arc.read(f'data/a{act:02}/p{subject}/s{i:02}.txt')
                    a=np.fromstring(raw.replace(b'\n',b',').strip(b',\r '),sep=',').reshape(125,45)
                    assert np.isfinite(a).all()
                    assert seen.setdefault(hashlib.sha256(a.tobytes()).digest(),subject)==subject
                    f,h=features(a)
                    ids.append(subject); labels.append(y); x.append(f); z.append(h)
    ids,y,x,z=map(np.asarray,(ids,labels,x,z))
    assert len(y)==2400
    result={}
    for outer in sorted(PEOPLE):
        def table(test):
            counts=np.zeros((5,5,5),dtype=int)
            for person in sorted(test):
                itrain=(ids!=outer)&(ids!=person)
                itest=ids==person
                assert not set(ids[itrain]) & {person,outer}
                m,h=(classify(a,y,itrain,itest) for a in (x,z))
                np.add.at(counts,(y[itest],m,h),1)
            assert np.all(counts.sum((1,2))==60*len(test))
            return counts.tolist()
        result[f'p{outer}']=dict(dev=table(PEOPLE-{outer}),test=table({outer}))
    dest=HERE/'tables.json'
    contents=json.dumps(result,sort_keys=True,separators=(',',':')).encode()
    if dest.exists(): assert dest.read_bytes()==contents
    else: dest.write_bytes(contents)
    print('Prediction table SHA256',hashlib.sha256(contents).hexdigest())

if __name__=='__main__':
    import sys
    prepare(Path(sys.argv[1]))
