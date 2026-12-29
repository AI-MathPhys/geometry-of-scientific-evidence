"""Apply the unchanged classifier to the five original CIFAR-10 training batches."""
from pathlib import Path
import sys, tarfile
import numpy as np
import predict


def training_images(data):
    with tarfile.open(predict.verify(data/'cifar-10-binary.tar.gz')) as f:
        batches = [np.frombuffer(f.extractfile(
            f'cifar-10-batches-bin/data_batch_{i}.bin').read(), dtype=np.uint8)
                   for i in range(1,6)]
    batch = np.stack(batches).reshape(50000, 3073)
    assert np.all(np.bincount(batch[:,0]) == 5000)
    return batch[:,0], batch[:,1:].reshape(-1,3,32,32).transpose(0,2,3,1)


if __name__=='__main__':
    predict.images=training_images
    predict.predict(Path(sys.argv[1]),Path(sys.argv[2]))
