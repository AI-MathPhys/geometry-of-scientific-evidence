"""Read-only comparison of DAG-Cert v2.0.2 with arXiv:2612.02877v1. Python 3.10+.

Save the following four files in one folder, then run
  python contributing/tools/verify_dag_review.py folder
The only output written is the CSV comparison in that folder. No research code is run.
  v2.zip          https://zenodo.org/api/records/24672858/files/AI-MathPhys-dag-cert-v2.0.2.zip/content
  zenodo.pdf      https://zenodo.org/api/records/24672266/files/Certify_the_Decision_Not_the_Outcome_Preprint.pdf/content
  arxivsrc.tar.gz https://arxiv.org/src/2612.02877v1
  arxiv.pdf       https://arxiv.org/pdf/2612.02877v1
Install pypdf to also check page references and page counts. Input files are trusted
scholarly archives. The program reads their text and selected tables without extraction.
"""
import csv, io, json, hashlib, sys, re, zipfile, tarfile, statistics
from pathlib import Path
from collections import Counter
if len(sys.argv) != 2:
    sys.exit("Usage: python contributing/tools/verify_dag_review.py folder")
if not __debug__:
    sys.exit("Run with assertions enabled.")
root = Path(sys.argv[1])
repo = Path(__file__).resolve().parents[2]
local_pdf = repo/'papers/BED-experimental-design/BED-001-dag-cert/paper/main.pdf'
assert local_pdf.read_bytes() == (root/'zenodo.pdf').read_bytes()
for name, digest in [
    ('arxivsrc.tar.gz','7e19576a6a61dc049d6a597e9441a2e71da9aaecac2d37418017dc6c56cff52f'),
    ('arxiv.pdf','a6c49ddec57f4f93e50f923cd8726528f5ca91bbd5f350eaabd4d8797b302227'),
]:
    assert hashlib.sha256((root/name).read_bytes()).hexdigest() == digest, name
for file, checksum in [('v2.zip','bdc83d738ef20ed431e0c2e254b87f3f'),
                       ('zenodo.pdf','520336105b40fee1d4eac2a59de0df58')]:
    assert hashlib.md5((root/file).read_bytes()).hexdigest()==checksum
z=zipfile.ZipFile(root/'v2.zip')
prefix='dag-cert-2.0.2/'
assert z.read(prefix+'manuscript/dag_cert_manuscript.pdf')==(root/'zenodo.pdf').read_bytes()
f=z.read(prefix+'manuscript/dag_cert_manuscript.tex').decode()
with tarfile.open(root/'arxivsrc.tar.gz') as a:
    s=a.extractfile('main.tex').read().decode()
index=[row.split(' | ',5) for row in z.read(prefix+'lean/RESULTS_INDEX.md').decode().splitlines() if re.match(r'^\| [0-9]',row)]
def results(t):
    return [m for m in re.finditer(r'\\begin\{(theorem|lemma|proposition|corollary|counterexample)\}(.*?)\\end\{\1\}',t,re.S)]
full,short=map(results,[f,s])
def labs(m):
    return re.findall(r'\\label\{(.*?)\}',m[2])
def canonical(m):
    return re.sub(r'\s+',' ',re.sub(r'\\label\{[^}]+\}','',m[2])).strip()
assert len(full)==len(index)==146 and len(short)==25
# Manually located in the shorter paper and checked below, in source order.
dest=['2.1','2.2','2.3','2.4','A.1','A.2','A.3','A.4','A.5','A.6','B.2','B.3',
      'C.2','C.3','C.4','C.5','C.6','C.7','C.8','D.1','D.2','D.3','D.4','D.5','J.1']
pp=[3,4,5,6,17,17,17,18,19,19,23,24,26,27,29,30,32,33,34,36,37,38,39,40,68]
def pages(file):
    try:
        from pypdf import PdfReader
    except ImportError:
        print('No pypdf. Skipping page checks for',file)
        return None
    return [re.sub(r'\s','',p.extract_text()) for p in PdfReader(root/file).pages]
longpages=pages('zenodo.pdf')
shortpages=pages('arxiv.pdf')
if longpages:assert len(longpages)==257
if shortpages:assert len(shortpages)==80
# Research grouping and recommended treatment. These are editorial judgements.
ranges=[
(1,9,'Core geometry and main claims','Keep in BED-001'),
(10,14,'Independent observations and active sampling','Use as baselines'),
(15,19,'Lookahead, margins and progress gates','Keep with acquisition analysis'),
(20,27,'Sparse witnesses and acquisition separations','Keep with BED-001, especially the production caveats'),
(28,34,'Growing graphs and completeness','Baseline for discovery'),
(35,35,'Censored discovery and statistical information','BED-007'),
(36,36,'Robust structural validation','BED-007 boundary'),
(37,38,'Posterior tails and fixed-feature coverage','Core and comparison for BED-008'),
(39,41,'Nuisance coupling and estimability','GSE-IDN-008'),
(42,45,'Robustness and distribution-free validity','Keep in BED-001'),
(46,51,'Fixed-pilot completion','Validation programme, conditional'),
(52,58,'Variance adaptation and lower bound','Validation programme, conditional'),
(59,63,'Heterogeneous costs and precision','Validation programme, conditional'),
(64,67,'Persistent evidence and gap sensitivity','Validation programme, conditional'),
(68,75,'Zero tolerance and exterior separation','Boundary case for GSE-IDN-008'),
(76,81,'Information games and lower bounds','Baseline for BED-007 and statistical follow-up'),
(82,83,'Margins and the cost of discovery','BED-007'),
(84,91,'Correlated discovery and confirmation','Baseline for BED-007 and GSE-IDN-008'),
(92,99,'Unknown variance and local evidence','Reserve for a new statistical theorem'),
(100,110,'Selective versus eager maintenance','Reserve for a computation paper'),
(111,118,'Recursive PUCT coverage','Reserve for a computation paper'),
(119,121,'Residual structure and partial identification','Boundary with BED-003 and GSE-IDN-008'),
(122,128,'Observable contrasts, rank and restricted panels','GSE-IDN-008'),
(129,137,'Structural posterior risk and integration','BED-008'),
(138,139,'Adversarial games','Reserve for a new sequential theorem'),
(140,145,'Representation and maintenance cost','Reserve for a computation paper'),
(146,146,'Numerical enclosures','Supporting lemma')]
rows=[]
matched=set()
for n,(m,x) in enumerate(zip(full,index),1):
    assert int(x[0][2:])==n and set(labs(m)).intersection(re.findall(r'`([^`]+)`',x[3]))
    num=x[2].split('**')[1]
    page=int(re.search(r'p\. (\d+)',x[2])[1])
    if longpages:assert num.replace(' ','') in longpages[page-1]
    a=next((i for i,b in enumerate(short) if set(labs(m))&set(labs(b))),None)
    note='No separate numbered match'
    if n==33:
        assert a is None and 'thm:observable-completeness' in labs(short[17])
        a=17
    if a is not None:
        assert a not in matched
        matched.add(a)
        if shortpages:assert short[a][1].capitalize()+dest[a] in shortpages[pp[a]-1]
        if canonical(m)==canonical(short[a]):note='Same statement after labels and whitespace'
        elif n==19:note='Reduced to progress-gate result'
        elif n==33:note='Renamed label and edited text'
        else:note='Matched label with edited text'
    topic,decision=next((u,v) for lo,hi,u,v in ranges if lo<=n<=hi)
    rows.append([n,num,page,labs(m)[0],x[4],note,dest[a] if a is not None else '',pp[a] if a is not None else '',topic,decision])
assert len(matched)==25
print('Statements',Counter(row[5] for row in rows))
print('Archive index status',Counter(row[4] for row in rows))
with (root/'DAG-Cert-146-results.csv').open('w',encoding='utf-8',newline='') as file:
    w=csv.writer(file,lineterminator='\n')
    w.writerow(['Index','Zenodo result','Zenodo page','Source label','Lean status per archive','arXiv v1 comparison','arXiv result','arXiv page','Topic','Suggested treatment'])
    w.writerows(rows)
# Tables from the versioned repository archive. Do not execute experiment code.
base=prefix+'results/bayesian_ucd_v1/'
def ingest(key):
    outputs=[]
    for name in sorted(x for x in z.namelist() if x.startswith(base+key) and x.endswith('.csv')):
        d,b=name.rsplit('/',1)
        manifest=json.loads(z.read(d+'/manifest.json'))
        raw=z.read(name)
        assert hashlib.sha256(raw).hexdigest()==manifest['files'][b]['sha256']
        outputs.append(list(csv.DictReader(io.StringIO(raw.decode('utf-8-sig')))))
    return outputs
a,=ingest('v26')
b,=ingest('v28')
c,=ingest('v34_intrinsic')
d,e=ingest('v36')
print('Archived rows',list(map(len,(a,b,c,d,e))),sum(map(len,(a,b,c,d,e))))
assert len({r['condition'] for r in a})==18 and sum(map(len,(a,b,c,d,e)))==71575
def show(data,key,fields):
    for policy in sorted({r[key] for r in data}):
        obs=[r for r in data if r[key]==policy]
        def calc(v):
            return int(v=='True') if v in ['False','True'] else float(v)
        print(policy,len(obs),{k:round(statistics.mean(calc(r[k]) for r in obs),6) for k in fields})
show(a,'policy',['certified','error','optimality_ratio'])
show([r for r in b if r['stopping_mode']=='exact_opposing'],'policy',['certified','n_evaluations','total_runtime_s'])
show([r for r in c if r['part']=='B_guard_isolation'],'policy',['certified','n_evaluations'])
show(d,'method',['certified','n_evaluations','total_cost','integration_time_s'])
for k in ('zero','moderate','tight'):
    print('Cell median',k,statistics.median(float(r['tightness_ratio']) for r in e if r['m_pol']=='6' and r['margin_regime']==k))
def matched_rows(n):
    r={(x['depth'],x['feature_dim'],x['seed']):x for x in d if x['method']=='structural_intersection_M'+str(n)}
    assert len(r)==500
    return r
r4,r6=matched_rows(4),matched_rows(6)
assert r4.keys()==r6.keys()
for k in ['certified','n_evaluations','n_expansions','total_cost','cert_prob_at_stop']:
    print('4 vs 6 matched campaigns with different '+k,sum(r4[i][k]!=r6[i][k] for i in r4))
