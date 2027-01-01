"""Build the input table for a blind, within-superclass CIFAR-100N study."""
import hashlib
from collections import Counter
import json
from pathlib import Path
import pickletools
import sys
import tarfile
import zipfile
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'cifar'))
import predict

LABELS = 'bd2d80409754d420292d622e15e25248ba21e37d27429efac49c8da723f44394'
SEED = 20270102


def load(data):
    path = data / 'cifar-100-binary.tar.gz'
    with path.open('rb') as stream:
        assert hashlib.file_digest(stream, 'md5').hexdigest() == '03b5dce01913d631647c71ecec9e9cb8'
    with tarfile.open(path) as tar:
        def content(name):
            return tar.extractfile('cifar-100-binary/'+name).read()
        train = np.frombuffer(content('train.bin'), dtype=np.uint8).reshape(50000, 3074)
        names = content('fine_label_names.txt').decode().splitlines()
        groups = content('coarse_label_names.txt').decode().splitlines()
    label_path = data / 'CIFAR-100_human.pt'
    assert predict.digest(label_path) == LABELS
    with zipfile.ZipFile(label_path) as stream:
        payload = stream.read('CIFAR-100_human/data.pkl')
    labels = {}
    field = None
    for op, value, _ in pickletools.genops(payload):
        if op.name != 'BINUNICODE':
            continue
        if value in ('clean_label', 'noisy_label'):
            field = value
        if field and len(value) == 400000:
            labels[field] = np.frombuffer(value.encode('latin1'), dtype='<i8')
            field = None
    coarse, fine = train[:, 0], train[:, 1]
    human = labels['noisy_label']
    assert np.array_equal(labels['clean_label'], fine)
    assert len(names) == 100 and len(groups) == 20 and human.min() == 0 and human.max() == 99
    assert np.all(np.bincount(fine) == 500)
    classes = np.stack([np.unique(fine[coarse == g]) for g in range(20)])
    assert classes.shape == (20, 5) and len(set(classes.ravel())) == 100
    return train, names, groups, classes, human


def classify(train, names, classes, weights):
    import clip
    from PIL import Image
    import torch
    device = 'cuda' if torch.cuda.is_available() else 'cpu'
    print(torch.__version__, device, flush=True)
    torch.set_num_threads(6)
    torch.backends.cuda.matmul.allow_tf32 = False
    torch.backends.cudnn.allow_tf32 = False
    torch.backends.cudnn.deterministic = True
    model, prep = clip.load(str(predict.verify(weights / 'ViT-B-32.pt')), device='cpu', jit=False)
    model.eval().float().to(device)
    with torch.inference_mode():
        tokens = clip.tokenize(['a photo of a '+n.replace('_', ' ')+'.' for n in names])
        text = model.encode_text(tokens.to(device))
        text /= text.norm(dim=-1, keepdim=True)
        preds = []
        for i in range(0, len(train), 64):
            block = train[i:i+64]
            images = block[:, 2:].reshape(-1, 3, 32, 32).transpose(0, 2, 3, 1)
            x = torch.stack([prep(Image.fromarray(img)) for img in images])
            features = model.encode_image(x.to(device))
            scores = (features / features.norm(dim=-1, keepdim=True)) @ text.T
            assert torch.isfinite(scores).all()
            selected = np.take_along_axis(scores.cpu().numpy(), classes[block[:, 0]], axis=1)
            preds.extend(selected.argmax(1).tolist())
            if i % 8192 == 0:
                print(i, flush=True)
    return np.array(preds)


def prepare(data, weights, out):
    train, names, groups, classes, human = load(data)
    out.mkdir(exist_ok=True, parents=True)
    file = out / 'clip.csv'
    if not file.exists():
        m = classify(train, names, classes, weights)
        file.write_text('prediction\n'+''.join(str(int(x))+'\n' for x in m), encoding='ascii', newline='\n')
    m = np.loadtxt(file, dtype=int, skiprows=1)
    assert m.shape == (50000,) and m.min() == 0 and m.max() == 4
    rng = np.random.default_rng(SEED)
    fingerprints = [hashlib.sha256(row[2:].tobytes()).digest() for row in train]
    counts = Counter(fingerprints)
    keep = np.array([counts[k] == 1 for k in fingerprints])
    assert keep.sum() == 49972
    rows = []
    for g, labels in enumerate(classes):
        for y, label in enumerate(labels):
            order = rng.permutation(np.flatnonzero((train[:, 1] == label) & keep))[:490]
            assert len(order) == 490
            for j, idx in enumerate(order):
                answer = np.flatnonzero(labels == human[idx])
                rows.append([int(j >= 245), g, y, int(m[idx]), int(answer[0]) if len(answer) else 5])
    assert len(rows) == 49000
    (out / 'study-data.json').write_text(json.dumps(rows, separators=(',', ':')), encoding='ascii')
    meta = dict(seed=SEED, labels=LABELS, images=predict.digest(data / 'cifar-100-binary.tar.gz'),
                weights=predict.HASHES['ViT-B-32.pt'], predictions=predict.digest(file),
                data=predict.digest(out / 'study-data.json'),
                tasks={groups[g]: [names[k] for k in labels] for g, labels in enumerate(classes)})
    (out / 'inputs.json').write_text(json.dumps(meta, indent=2)+'\n', encoding='utf8', newline='\n')
    print('Verified input rows', len(rows), meta['data'])


if __name__ == '__main__':
    prepare(*map(Path, sys.argv[1:]))
