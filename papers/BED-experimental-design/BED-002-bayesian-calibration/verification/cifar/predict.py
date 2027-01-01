"""Run frozen CLIP on the original test images. Never load annotations here."""
import hashlib
from pathlib import Path
import tarfile
import sys
import numpy as np

NAMES = "airplane automobile bird cat deer dog frog horse ship truck".split()
HASHES = {
    'cifar-10-binary.tar.gz': 'c4a38c50a1bc5f3a1c5537f2155ab9d68f9f25eb1ed8d9ddda3db29a59bca1dd',
    'ViT-B-32.pt': '40d365715913c9da98579312b702a82c18be219cc2a73407c4526f58eba950af',
    'cifar10h-counts.npy': '9b36b4550349af56c79083356312eb4af856cc5fd3caf1f669d40b9d0bbb69ff',
    'cifar10h-probs.npy': '436ae98620e00073f9d08585ac870573b588853e7af9f54eb1647408114af77d'
}


def digest(path):
    with path.open('rb') as fp:
        return hashlib.file_digest(fp, 'sha256').hexdigest()


def verify(path):
    if digest(path) != HASHES[path.name]:
        raise ValueError(f"Unexpected input: {path.name}")
    return path


def images(data):
    with tarfile.open(verify(data / 'cifar-10-binary.tar.gz')) as f:
        batch = f.extractfile('cifar-10-batches-bin/test_batch.bin').read()
    x = np.frombuffer(batch, dtype=np.uint8).reshape(10000, 3073)
    assert np.all(np.bincount(x[:, 0]) == 1000)
    return x[:, 0], x[:, 1:].reshape(-1, 3, 32, 32).transpose(0, 2, 3, 1)


def predict(data, out):
    import clip
    from PIL import Image
    import torch
    import torchvision
    device = 'cuda' if torch.cuda.is_available() else 'cpu'
    print(torch.__version__, torchvision.__version__, device, flush=True)
    torch.set_num_threads(6)
    torch.backends.cuda.matmul.allow_tf32 = False
    torch.backends.cudnn.allow_tf32 = False
    torch.backends.cudnn.deterministic = True
    _, x = images(data)
    model, prep = clip.load(str(verify(data / 'ViT-B-32.pt')), device='cpu', jit=False)
    model.eval().float().to(device)
    with torch.inference_mode():
        labels = model.encode_text(clip.tokenize([f'a photo of a {n}.' for n in NAMES]).to(device))
        labels /= labels.norm(dim=-1, keepdim=True)
        outputs = []
        for i in range(0, len(x), 64):
            batch = torch.stack([prep(Image.fromarray(img)) for img in x[i:i+64]])
            feat = model.encode_image(batch.to(device))
            scores = (feat / feat.norm(dim=-1, keepdim=True)) @ labels.T
            assert torch.isfinite(scores).all()
            outputs.append(scores.argmax(dim=1).cpu().numpy())
            if i % 1024 == 0:
                print(i, flush=True)
    out.mkdir(exist_ok=True, parents=True)
    np.savetxt(out / 'clip.csv', np.concatenate(outputs), fmt='%d', header='prediction', comments='')
    print('Completed', len(x), digest(out / 'clip.csv'))


if __name__ == '__main__':
    predict(Path(sys.argv[1]), Path(sys.argv[2]))
