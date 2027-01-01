"""Post-hoc check for identical image arrays and influence of repeated rows."""
from pathlib import Path
import sys,hashlib,json
from collections import Counter
import numpy as np
from analysis import losses,save,load
from predict import images
from predict_transfer import training_images
from transfer import read_annotations

def keys(images):
    return [hashlib.sha256(x.tobytes()).digest() for x in images]

def check(data,out,transfer):
    y,x = training_images(data)
    _,h = images(data)
    train,test = keys(x),keys(h)
    train_counts,test_counts = Counter(train),Counter(test)
    shared = set(train_counts)&set(test_counts)
    _,_,_,dev = load(data,out,False)
    _,_,_,held = load(data,out,True)
    report = dict(cross_archive_hashes=len(shared),cross_archive_rows=sum(train_counts[k] for k in shared),
                  repeated_test_rows=len(test)-len(test_counts), repeated_training_rows=len(train)-len(train_counts),
                  dev_held_shared_hashes=len({test[i] for i in dev.flat}&{test[i] for i in held.flat}))
    keep = np.array([train_counts[k]==1 and k not in shared for k in train])
    m = np.loadtxt(transfer/'clip.csv',skiprows=1,dtype=int)
    ann = read_annotations(data/'CIFAR-10_human.pt')
    votes = sum(np.eye(10)[ann['random_label'+str(i)]] for i in (1,2,3))/3
    rules = json.loads((out/'decoders.json').read_text())
    idx = np.stack([np.flatnonzero(y==i) for i in range(10)])
    rows = losses(m[idx],votes[idx],rules)
    report['unique_transfer_images'] = int(keep.sum())
    report['worst_without_shared_or_repeated'] = {key:max(float(e[keep[ix]].mean()) for e,ix in zip(row,idx)) for key,row in rows.items()}
    print(report)
    save(transfer/'overlap.json',report)

if __name__=='__main__':
    check(*map(Path,sys.argv[1:]))
