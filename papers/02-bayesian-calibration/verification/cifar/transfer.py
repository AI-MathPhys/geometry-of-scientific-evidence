"""Apply frozen questions to CIFAR-10N. No training or selection."""
import json
from pathlib import Path
import pickletools
import sys
import zipfile
import numpy as np
from predict import digest, NAMES
from predict_transfer import training_images
from analysis import losses, save, hashes

SOURCE = Path(__file__).resolve().parent
FREEZE = 'c8bb4fa235784d07ad120baa9661731c117717942639906dc86906148d2a02fb'
LABELS = '873e69c39cb9b5e97fb6bae2d60bb59b38a5cbc31d2b868f7903dcb2b9dd2310'


def read_annotations(path):
    """Parse the six arrays from the pinned archive without executing pickle."""
    assert digest(path) == LABELS
    names = ['clean_label','aggre_label','worse_label','random_label1','random_label2','random_label3']
    labels = {}
    with zipfile.ZipFile(path) as f:
        buffer = f.read('archive/data.pkl')
    pending = None
    for op,v,_ in pickletools.genops(buffer):
        if op.name != 'BINUNICODE':
            continue
        if v in names:
            assert pending is None and v not in labels
            pending = v
        if len(v) == 400000:
            assert pending
            labels[pending] = np.frombuffer(v.encode('latin1'), dtype='<i8')
            pending = None
    assert list(labels) == names
    assert all(a.shape == (50000,) and a.min() >= 0 and a.max() < 10 for a in labels.values())
    return labels


def bands(rows):
    errors = np.stack([rows[k] for k in ['J','S','R']], axis=-1)
    stacked = np.concatenate([errors, errors[:,:,1:] - errors[:,:,:1]], axis=2)
    mu = stacked.mean(1)
    rng = np.random.default_rng(20261230)
    n = stacked.shape[1]
    maxima = np.zeros((10000,2))
    for c, samples in enumerate(stacked):
        centered = samples - mu[c]
        for start in range(0,len(maxima),100):
            ix = rng.integers(0,n,(100,n))
            dev = np.abs(centered[ix].mean(axis=1))
            both = np.column_stack((dev.max(1),dev[:,3:].max(1)))
            maxima[start:start+100] = np.maximum(maxima[start:start+100],both)
    r,s = np.quantile(maxima, .95, axis=0,method='higher').tolist()
    contrasts = {}
    for col,name in enumerate(['S','R'],1):
        delta = mu[:,col+2]
        gain = float(mu[:,col].max()-mu[:,0].max())
        low,high = float(delta.min()),float(delta.max())
        contrasts[name+'-J'] = dict(gain=gain, bounds=[max(gain-2*r,low-r),min(gain+2*r,high+r)],
                                   paired_only_sensitivity=[low-s,high+s],paired_class_gains=delta.tolist())
    return dict(contrasts=contrasts, band_radius=r, paired_radius=s, bootstrap_seed=20261230)


def main(data, frozen, out):
    assert digest(frozen/'freeze.json') == FREEZE
    assert hashes(frozen) == json.loads((frozen/'freeze.json').read_text())
    rules = json.loads((frozen/'decoders.json').read_text())
    y,_ = training_images(data)
    ann = read_annotations(data/'CIFAR-10_human.pt')
    assert np.array_equal(y,ann['clean_label'])
    idx = np.stack([np.flatnonzero(y==i) for i in range(10)])
    assert idx.shape == (10,5000)
    h = sum(np.eye(10)[ann['random_label'+str(i)][idx]] for i in (1,2,3))/3
    m = np.loadtxt(out/'clip.csv',dtype=int,skiprows=1)
    assert m.shape == (50000,) and ((0<=m)&(m<10)).all()
    rows = losses(m[idx],h,rules)
    result = bands(rows)
    result.update(questions_and_decoders=FREEZE, classes=NAMES, n_images=50000, votes=150000,
                  hashes={str(path.name):digest(path) for path in
                          [out/'clip.csv',data/'CIFAR-10_human.pt',SOURCE/'transfer.md',
                           SOURCE/'predict_transfer.py',SOURCE/'transfer.py']},errors={})
    for k,v in rows.items():
        means = v.mean(1)
        result['errors'][k] = dict(macro=float(means.mean()),worst=float(means.max()),
                                   hardest=NAMES[means.argmax()],classes=means.tolist())
    save(out/'results.json',result)
    print(result['contrasts'])
    print({k:round(v['worst'],6) for k,v in result['errors'].items()})

if __name__=='__main__':
    main(*map(Path,sys.argv[1:]))
