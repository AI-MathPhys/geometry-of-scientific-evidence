"""Reproduce the exported results without invoking an agent."""
import csv
from pathlib import Path
import sys
import math
import json
folder=Path(__file__).resolve().parent
sys.path.insert(0,str(folder))
from runner import evaluate, METHODS, GRID

def compare(name,results):
    with (folder/name).open(encoding='utf8',newline='') as file:
        saved=list(csv.DictReader(file))
    assert len(saved)==len(results)
    for expected,actual in zip(saved,results):
        assert expected.keys()==actual.keys()
        for k,v in actual.items():
            if type(v) in (int,float):
                assert math.isclose(float(expected[k]),v,rel_tol=0,abs_tol=1e-9),(name,k,v)
            else:
                assert expected[k]==str(v),(name,k,v)

plan=json.loads((folder/'protocol.json').read_text(encoding='utf8'))
summary=[]; points=[]
for split in plan['splits']:
    report,curves=evaluate(split)
    for name in METHODS:
        summary.append(dict(participant=split,method=name,**report[name]))
        points.extend(dict(participant=split,method=name,**row) for row in curves[name])
assert len(summary)==40 and len(points)==440
compare('deployment.csv',summary)
compare('curves.csv',points)
print('Verified 40 deployment rows and 440 frozen operating points.')
