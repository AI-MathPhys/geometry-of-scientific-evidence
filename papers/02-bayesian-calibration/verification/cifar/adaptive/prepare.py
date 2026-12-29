"""Register an executable experiment next to an existing PWO manuscript review."""
import json
from pathlib import Path
import shutil
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from analysis import load, save, hashes
from predict import digest
from predict_transfer import training_images
from transfer import read_annotations, FREEZE


def inputs(data, dest):
    run = HERE.parent / 'run'
    transfer = HERE.parent / 'transfer'
    assert digest(run / 'freeze.json') == FREEZE
    assert hashes(run) == json.loads((run / 'freeze.json').read_text())
    assert digest(transfer / 'clip.csv') == json.loads((transfer / 'results.json').read_text())['hashes']['clip.csv']
    m, h, _, train = load(data, run, False)
    u, v, _, test = load(data, run, True)
    assert not np.intersect1d(train, test).size
    y, _ = training_images(data)
    ann = read_annotations(data / 'CIFAR-10_human.pt')
    assert np.array_equal(y, ann['clean_label'])
    idx = np.stack([np.flatnonzero(y == i) for i in range(10)])
    votes = sum(np.eye(10)[ann['random_label'+str(i)][idx]] for i in (1, 2, 3)) / 3
    labels = np.loadtxt(transfer / 'clip.csv', dtype=int, skiprows=1)[idx]
    assert labels.shape == (10, 5000) and labels.min() == 0 and labels.max() == 9
    np.savez_compressed(dest, m=m, h=h, u=u, v=v, labels=labels, votes=votes)


def main(panel, data):
    work = panel.resolve() / 'research-workspace'
    studies = work / 'studies'
    studies.mkdir(parents=True, exist_ok=True)
    inputs(data, studies / 'channels.npz')
    shutil.copyfile(HERE / 'experiment.py', studies / 'experiment.py')
    shutil.copyfile(HERE / 'reverse.py', studies / 'reverse.py')
    shutil.copyfile(HERE / 'registry.json', work / 'research.json')
    print('Registered adaptive review study', digest(studies / 'channels.npz'))


if __name__ == '__main__':
    main(*map(Path, sys.argv[1:]))
