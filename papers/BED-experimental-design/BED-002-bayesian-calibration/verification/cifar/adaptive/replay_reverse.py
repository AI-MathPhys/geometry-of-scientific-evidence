"""Score the archived policies on the two joined H halves, without a solver."""
import json
from pathlib import Path
import sys

import numpy as np


def replay(run, data):
    rules = json.loads((run / 'rules.json').read_text())
    details = json.loads((run / 'result.json').read_text())['details']
    with np.load(data, allow_pickle=False) as d:
        machines = np.stack([d['m'], d['u']]).reshape(2, 10, 500)
        human = np.stack([d['h'], d['v']]).reshape(2, 10, 500, 10)
    for name, frozen in rules.items():
        rate = np.array(frozen['q'])
        decoder = np.array(frozen['decoder'])
        usage = rate[machines].mean()
        if usage < .5:
            rate += (1.-rate)*((.5-usage)/(1.-usage))
        else:
            rate -= rate*((usage-.5)/usage)
        assert abs(rate[machines].mean()-.5) < 1e-10
        errors = []
        for y in range(10):
            loss = 0.
            for m, votes in zip(machines[:, y].ravel(), human[:, y].reshape(-1, 10)):
                paid = sum(w*decoder[10+2*m+((frozen['mask'] >> h) & 1), y]
                           for h, w in enumerate(votes))
                loss += (1.-rate[m])*(1.-decoder[m, y]) + rate[m]*(1.-paid)
            errors.append(loss/1000)
        saved = details['rows'][name]
        assert np.allclose(errors, saved['class_errors'], atol=1e-10, rtol=0)
        print(name, 'matched all ten class errors')


if __name__ == '__main__':
    replay(Path(sys.argv[2]) if len(sys.argv) > 2 else Path(__file__).with_name('reverse'), Path(sys.argv[1]))
