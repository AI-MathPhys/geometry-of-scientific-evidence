"""Refit round 2 on 20 stratified half-splits. Only guest Python runs the frozen source."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path

import numpy as np
from pwo import python_guest

HERE = Path(__file__).resolve().parent
SEEDS = range(20270104, 20270124)
PIN = 'e53fd670e5607e9f6db860ead6d327f3d461b9d86e076cc9989594a714d97ce5'


def read(path):
    return json.loads(path.read_text(encoding='utf8'))


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(table, folder, workers):
    assert digest(table) == read(HERE/'inputs.json')['data']
    freeze = read(folder/'freeze.json')
    assert digest(folder/'experiment.py') == freeze['source_hash'] == PIN
    source = (folder/'experiment.py').read_bytes().decode()
    metrics = set(freeze['design']['metrics'])
    data = np.array(read(table), dtype=int)[:,1:]
    strata = [np.where((data[:,0] == g) & (data[:,1] == y))[0] for g in range(20) for y in range(5)]
    assert len(data) == 49000 and all(len(s) == 490 for s in strata)

    def refit(seed):
        rng = np.random.default_rng(seed)
        assignment = np.array([rng.permutation(s) for s in strata])
        left, right = [a.ravel() for a in np.split(assignment, 2, axis=1)]
        assert len(np.intersect1d(left,right)) == 0
        fit = python_guest.execute(source, 'fit', data[left].tolist(), seed=seed, seconds=300)
        rows = python_guest.execute(source, 'score', data[right].tolist(), state=fit)
        assert len(rows) == 20 and {r['group'] for r in rows} == set(range(20))
        assert all(set(r)==metrics|{'group'} and all(np.isfinite(v) for v in r.values()) for r in rows)
        return dict(seed=seed, split_sha256=hashlib.sha256(assignment.astype('<i4').tobytes()).hexdigest(),
                    rows=rows)

    with ThreadPoolExecutor(max_workers=workers) as pool:
        return list(pool.map(refit, SEEDS))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('table', type=Path)
    parser.add_argument('--round-dir', type=Path, default=HERE/'round-2')
    parser.add_argument('--workers', type=int, choices=range(1,5), default=2)
    args = parser.parse_args()
    print(json.dumps(run(args.table, args.round_dir, args.workers), indent=2, allow_nan=False))
