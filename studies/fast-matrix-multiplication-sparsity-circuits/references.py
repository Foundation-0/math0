"""Pin the comparator data used by the experiments and the table join."""
from pathlib import Path
import json,csv,hashlib,sys,re,subprocess,base64
from urllib.request import urlopen

PERM='28f5876c6f31eef50c03b5f72991104df2bd1dbb'
HE='8822c8e8dcb56e1a53a3cdc243ba14bba4d840bd'
LILLE='292ac448da19ffbcaa4df8a9a425dc78834e2d5a'
OLD='dc788845d7384238c2f03d6ffcb6ee8c6f3be502'
REPO='dronperminov/FastMatrixMultiplication'
OBL='heht24-cyber/fmm-oblique-records'
DATA='sedoglavic/fmm_digest'
WORK=Path('.work')
BLOB='https://api.github.com/repos/'+REPO+'/git/blobs/f40c688bb478da12af549a7a00e35a58787a0727'
BINARY={'binary.json':BLOB,
        '445-60-mod2.exp':'schemes/known/jakobmoosbauer_flips/445-60-mod2.exp',
        '455_73.m':'schemes/known/Yamato-Arai_adap/455_73.m',
        '4x5x6_m89_Z2.json':'schemes/results/Z2/4x5x6_m89_Z2.json',
        'past.json':'schemes/status.json'}
def digest(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def dump(p,obj):Path(p).write_text(json.dumps(obj,indent=2,ensure_ascii=False)+'\n')
def retrieve():
    """Optional reconstruction of the search inputs. Verification is offline."""
    WORK.mkdir(exist_ok=True)
    for repo,oid,sub in [(REPO,PERM,'fmm'),(OBL,HE,'oblique')]:
        path=WORK/sub
        if not path.exists():
            path.mkdir()
            subprocess.run(['git','init','-q'],cwd=path,check=True)
            subprocess.run(['git','fetch','-q','--depth=1','https://github.com/'+repo+'.git',oid],cwd=path,check=True)
            subprocess.run(['git','checkout','-q','--detach',oid],cwd=path,check=True)
        if subprocess.check_output(['git','rev-parse','HEAD'],cwd=path,text=True).strip()!=oid:
            raise ValueError('unexpected revision')
    for local,repo,rev,src in [('lille.json',DATA,LILLE,'fmm_sota.json')]+[(p,REPO,OLD,v) for p,v in BINARY.items()]:
        uri=src if src==BLOB else f'https://raw.githubusercontent.com/{repo}/{rev}/{src}'
        with urlopen(uri,timeout=120) as response:
            data=response.read()
        if src==BLOB:data=base64.b64decode(json.loads(data)['content'])
        (WORK/local).write_bytes(data)
    for pin in json.loads(Path('sources/revisions.json').read_text()):
        for item in pin['files']:
            src=item['url'].split('/blob/'+pin['commit']+'/')[-1]
            if pin['commit']==OLD:local=WORK/next(k for k,v in BINARY.items() if v==src)
            elif pin['commit']==LILLE:local=WORK/'lille.json'
            else:local=WORK/('fmm' if pin['commit']==PERM else 'oblique')/src
            if digest(local)!=item['sha256']:raise ValueError('input mismatch')

def extract(lower):
    pins=[]
    for repo,sha,time,items in [
        (REPO,PERM,'21:04:19',[(name,'fmm/'+name) for name in ('docs/ranks.md','docs/additions.md','schemes/status.json','schemes/reduced_known.json')]),
        (OBL,HE,'21:04:19',[(name,'oblique/'+name) for name in ('RESULTS_TABLE.md','results_summary.json','schemes_classic_le16/9x11x11_m702_dyadic.json.gz')]),
        (DATA,LILLE,'21:04:54',[('fmm_sota.json','lille.json')]),
        (REPO,OLD,'21:05:55',[(v,k) for k,v in BINARY.items()])]:
        pins.append(dict(repository=repo,commit=sha,retrieved_utc='2026-12-29T'+time+'Z',
                    files=[dict(url=src if src==BLOB else f'https://github.com/{repo}/blob/{sha}/{src}',sha256=digest(WORK/local)) for src,local in items]))
    dump('sources/revisions.json',pins)
    with open(lower,newline='') as f:
        rows=[r for r in csv.DictReader(f) if re.fullmatch('MM[2-6]{3}',r['case']) and r['base']=='C']
    if len(rows)!=35:raise ValueError('expected 35 complex formats')
    dump('sources/lower.json',dict(file='tensor_lower_bounds.csv',sha256=digest(lower),field='C',
        rank_LB={'x'.join(r['case'][2:]):int(r['rank_LB']) for r in rows}))
    catalog=json.loads((WORK/'fmm/schemes/status.json').read_text())
    binary=json.loads((WORK/'fmm/schemes/reduced_known.json').read_text())
    docs=(WORK/'fmm/docs/additions.md').read_text()
    result={}
    for p,s in catalog.items():
        def best(k):
            return min((x['complexity'] for key in k for x in s['schemes'].get(key,[]) if x['rank']==s['ranks'][k[-1]]),default=None)
        row={**s['ranks'],'ZT_naive':best(['ZT']),'Z_naive':best(['ZT','Z']),'Q_naive':best(['ZT','Z','Q'])}
        result[p]=row
    for line in docs.splitlines():
        if not line.startswith('|') or '](../' not in line:continue
        p,r,domain,cost,baseline,*_=line.strip('|').replace('`','').split('|')
        p=p.strip()
        row=result[p]
        row.update(cse_rank=int(r),cse=int(re.search(r'\[(\d+)\]',cost)[1]),cse_naive=int(baseline))
    dump('sources/standard.json',result)
    dump('sources/legacy_costs.json',binary)
    lille={'x'.join(map(str,x['format'])):x['rank'] for x in json.loads((WORK/'lille.json').read_text())['entries']}
    dump('sources/lille.json',lille)
    rows=[]
    for x in json.loads((WORK/'oblique/results_summary.json').read_text())['records']:
        p='x'.join(map(str,x['format']))
        rows.append(dict(format=p,rank=x['rank'],ring=x['ring'],source=x['file'],Lille=lille.get(p),Q=result.get(p,{}).get('Q')))
    dump('sources/oblique.json',rows)
if __name__=='__main__':
    if sys.argv[1:] == ['fetch']:retrieve()
    else:extract(sys.argv[1])
