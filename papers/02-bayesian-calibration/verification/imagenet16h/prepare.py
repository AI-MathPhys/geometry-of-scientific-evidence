"""Prepare numeric inputs from OSF 2ntrf. Never emit participant fields or image names."""
import argparse
from collections import defaultdict
import csv
import hashlib
import json
from pathlib import Path
import numpy as np
from pwo import python_guest

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / 'cifar100/round-2'
TASKS = [
    ['bear','bird','cat','dog','elephant'],
    ['airplane','bicycle','boat','car','truck'],
    ['bottle','chair','clock','keyboard','knife'],
]
MODELS = ['alexnet','densenet161','googlenet','resnet152','vgg19']
LEVELS = [80,95,110,125]
SEED = 20270124


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def save(path, data):
    path.write_bytes((json.dumps(data, indent=2, allow_nan=False)+'\n').encode())


def load(human, machine):
    assert sha(human) == 'cb8321e05a99b1df8956ce3a7c2c88074898a23e028d928cfa7d118a7f560ec8'
    assert sha(machine) == '4f197144e299fbe24efb43c68eb65f9f45b082bc651f78ab2b1cd8678f07ad2e'
    responses = defaultdict(list)
    labels, models = {}, {}
    with human.open(encoding='utf8') as src:
        for row in csv.DictReader(src):
            name, level = row['image_name'], int(row['noise_level'])
            y = row['image_category']
            assert labels.setdefault(name,y) == y
            responses[name,level].append(row['participant_classification'])
    assert len(labels)==1200 and len(responses)==4800
    assert {len(v) for v in responses.values()} == {6,7}
    assert set(labels.values()) == set(sum(TASKS, [])) | {'oven'}
    assert all(a in labels.values() for answers in responses.values() for a in answers)
    with machine.open(encoding='utf8') as src:
        for row in csv.DictReader(src):
            name, level = row['image_name'], int(row['noise_level'])
            if level not in LEVELS:
                continue
            model = row['model_name']
            assert labels[name] == row['category'] and model in MODELS
            key = (name,level,model)
            assert key not in models
            models[key] = {y:float(row[y]) for y in set(labels.values())}
    assert len(models) == 24000
    return labels, responses, models


def tables(labels, responses, models, development=1):
    assert development in (1,6)
    rng = np.random.default_rng(SEED)
    groups = []
    split = {}
    for names in TASKS:
        for label in names:
            items = sorted(k for k,v in labels.items() if v==label)
            assert len(items) == 75
            for i,j in enumerate(rng.permutation(len(items))):
                split[items[j]] = int(i>=37)
    selected = {}
    for key in sorted(split):
        for level in LEVELS:
            answers = responses[key,level]
            idx = rng.permutation(len(answers))[:6 if split[key] else development]
            selected[key,level] = [answers[i] for i in idx]
    halves = [[],[]]
    margins = [[],[]]
    for names in TASKS:
        for level in LEVELS:
            for model in MODELS:
                group = len(groups)
                tmp = [[],[]]
                for name in sorted(split):
                    if labels[name] not in names:
                        continue
                    target = names.index(labels[name])
                    prob = np.array([models[name,level,model][k] for k in names])
                    assert np.isfinite(prob).all() and min(prob)>=0 and sum(prob)>0
                    prob /= prob.sum()
                    pred = int(prob.argmax())
                    margin = float(np.diff(np.sort(prob)[-2:])[0])
                    for answer in selected[name,level]:
                        h = names.index(answer) if answer in names else 5
                        tmp[split[name]].append(([group,target,pred,h],margin))
                threshold = float(np.median([v for _,v in tmp[0]]))
                assert len(tmp[0])==185*development and len(tmp[1])==1140
                for i in range(2):
                    for row, v in tmp[i]:
                        halves[i].append(row)
                        margins[i].append(int(v>threshold))
                groups.append(dict(group=group, classes=names, level=level, model=model, threshold=threshold))
    assert len(groups)==60 and len(split)==1125
    return groups, halves, margins


def prepare(human, machine, output):
    output.mkdir(exist_ok=True,parents=True)
    groups, halves, margins = tables(*load(human,machine))
    src = BASE/'experiment.py'
    seed = 2099872129
    assert sha(src) == 'e53fd670e5607e9f6db860ead6d327f3d461b9d86e076cc9989594a714d97ce5'
    source = src.read_bytes().decode()
    print('Fitting exact transferred program on',len(halves[0]),'development rows',flush=True)
    state = python_guest.execute(source,'fit',halves[0],seed=seed,seconds=300)
    enriched = [[],[]]
    for i in range(2):
        for row, bit in zip(halves[i],margins[i]):
            slack = state['groups'][str(row[0])]['dev_metrics']['dev_delta_cal']
            enriched[i].append(row+[bit,slack])
    save(output/'confidence-data.json',enriched)
    save(output/'base-state.json',state)
    save(output/'map.json',groups)
    save(output/'base-lock.json',dict(seed=seed, split_seed=SEED,
        files={k:sha(output/k) for k in ('base-state.json','confidence-data.json','map.json')},
        policy=sha(src), specification=sha(HERE/'transfer.json'),
        inputs=[sha(human),sha(machine)]))
    print('Frozen groups',len(groups),'evaluation rows',len(halves[1]), flush=True)


if __name__=='__main__':
    parser = argparse.ArgumentParser()
    for arg in ('human','machine','output'):
        parser.add_argument(arg,type=Path)
    args = parser.parse_args()
    prepare(args.human,args.machine,args.output)
