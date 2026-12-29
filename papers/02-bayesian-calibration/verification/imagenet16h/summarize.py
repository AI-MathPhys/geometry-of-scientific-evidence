"""Assemble the prespecified descriptive transfer comparison using stored group records."""
from pathlib import Path
import hashlib
import json
import math
import statistics

HERE = Path(__file__).resolve().parent


def read(root,name):
    return json.loads((root/name).read_bytes())


def summarize(root):
    groups = read(root,'map.json')
    def by_id(name):
        rows = read(root,name)
        assert len(rows)==60 and {r['group'] for r in rows}==set(range(60))
        assert all(math.isfinite(x) for r in rows for x in r.values())
        return {r['group']:r for r in rows}
    base, confidence = by_id('base-rows.json'), by_id('rows.json')
    assert len(groups)==60 and len({(tuple(r['classes']),r['level'],r['model']) for r in groups})==60
    assert len({r['group'] for r in groups})==60
    for g in range(60):
        assert abs(base[g]['worst_raw']-confidence[g]['worst_raw']) < 1e-9
        assert base[g]['dev_pred_adv'] in (0,1)
    flags = [i for i,r in base.items() if r['dev_pred_adv']]
    def assess(arm):
        if arm == 'class':
            keys=('gain_ar_a_25','gain_j_a_25','macro_delta_a_25')
            lookup=base
        else:
            keys=('gain_ar','gain_j','macro_change')
            lookup=confidence
        def subset(ids):
            if not ids:
                return dict(n=0)
            ar,j,harm = [[lookup[i][key] for i in ids] for key in keys]
            summary = dict(n=len(ids),ar_gain=statistics.mean(ar),j_gain=statistics.mean(j),
                           mean_harm=statistics.mean(harm),max_harm=max(harm),
                           guard=sum(x <= .01 for x in harm),
                           both_and_guard=sum(min(a,b)>=.01 and c<=.01 for a,b,c in zip(ar,j,harm)))
            if arm=='class':
                summary['ar_half_gain']=statistics.mean(base[i]['gain_ar_a_50'] for i in ids)
            return summary
        high = subset(flags)
        low = subset([i for i in base if i not in flags])
        outcome = 'INSUFFICIENT' if len(flags)<3 or low['n']==0 else (
            'PASS' if min(high['ar_gain'],high['j_gain'])>=.01
            and high['ar_gain']>low['ar_gain'] and high['guard']==high['n'] else 'FAIL')
        return dict(outcome=outcome, all=subset(range(60)), flagged=high, others=low,
                    by_task=[dict(classes=list(task), **subset([r['group'] for r in groups
                             if tuple(r['classes'])==task])) for task in sorted(set(tuple(r['classes']) for r in groups))],
                    by_level={str(k):subset([r['group'] for r in groups if r['level']==k])
                              for k in sorted(set(r['level'] for r in groups))})
    return dict(scope='Descriptive equal-weighted task/model/noise settings. Only three disjoint tasks. '
                'The same test images are reused across models and noise levels.',
                flags=flags, class_only=assess('class'), confidence=assess('confidence'))


if __name__=='__main__':
    report=summarize(HERE)
    if (HERE/'summary.json').exists():
        assert read(HERE,'summary.json')==report
    if (HERE/'assessment.json').exists():
        def sha(name):
            return hashlib.sha256((HERE/name).read_bytes()).hexdigest()
        assessment=read(HERE,'assessment.json')
        for name in ('transfer.json','summary.json','base-rows.json','rows.json'):
            assert sha(name)==assessment['inputs'][name]
        assert set(assessment['assessments'])=={'empirical','theory','novelty'}
        for lens in assessment['assessments'].values():
            assert set(lens)=={'astra','neon','fable'}
        assert sha('map.json')==read(HERE,'base-lock.json')['files']['map.json']
        assert sha('experiment.py')==read(HERE,'freeze.json')['source_hash']
        assert sha('rows.json')==read(HERE,'result.json')['raw_sha256']
        assert sha('freeze.json')==read(HERE,'result.json')['freeze_sha256']
        first=read(HERE,'diagnostics.json')
        more=read(HERE,'more-votes.json')
        assert len(first)==len(more)==60
        assert sum(min(r['ar'],r['j'])>=.01 for r in first)==10
        assert max(r['ratio'] for r in first if min(r['ar'],r['j'])>=.01)<1.5
        assert sum(min(r['ar'],r['j'])>=.01 for r in more)==7
        assert [r['group'] for r in more if r['flag']]==[11]
    print(json.dumps(report,indent=2,allow_nan=False))
