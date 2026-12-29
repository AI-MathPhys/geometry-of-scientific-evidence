"""A distribution-free sufficient test on development machine frequencies only."""
from collections import Counter
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent


def compute(path):
    meta = json.loads((HERE.parent.parent/'cifar100/inputs.json').read_bytes())
    assert hashlib.sha256(path.read_bytes()).hexdigest()==meta['data']
    counts = [Counter() for _ in range(20)]
    for split, task, _, machine, _ in json.loads(path.read_bytes()):
        if split == 0:
            counts[task][machine] += 1
    assert all(len(c)==5 and sum(c.values())==1225 for c in counts)
    outcome = []
    for name,c in zip(meta['tasks'],counts):
        minimum = Q(min(c.values()),sum(c.values()))
        outcome.append(dict(task=name,minimum=str(minimum),guaranteed_at_eighth=minimum>=Q(1,8),
                            guaranteed_at_three_eighths=minimum>=Q(3,8)))
    return outcome


if __name__=='__main__':
    result = compute(Path(sys.argv[1]))
    if (HERE/'budget.json').exists():
        assert result==json.loads((HERE/'budget.json').read_bytes())
    print(json.dumps(result,indent=2))
