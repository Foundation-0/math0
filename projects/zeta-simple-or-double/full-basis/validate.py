"""Fail closed on a mismatched board, search, source, or verifier receipt."""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import ast
import json
import re
import sys

root=Path(__file__).resolve().parent
def need(ok,msg):
    if not ok:
        raise ValueError(msg)
def read(name):
    return (root/name).read_text()
def digest(name):
    return sha256((root/name).read_bytes()).hexdigest()
def get(name):
    return json.loads(read(name))
def ratio(score):
    return Q(int(score['numerator']),int(score['denominator']))
def types(text):
    return re.findall(r'theorem candidate_.*?(?=:= by)',text,re.S)

for path in list(root.glob('*.py'))+[root/'live/nanoda.py']:
    need(not any(isinstance(n,ast.Assert) for n in ast.walk(ast.parse(path.read_text()))),path)
m=get('candidate.json')
s=read('Solution.lean')
board=get('live/record.log')
foundation='72fead102f663d5c7a407964a13dc0cf9d977207'
need(board['track']=='simple-or-double' and board['rhFoundationCommit']==foundation,'pin')
old=ratio(board['exactRational'])
new=ratio(m['score'])
need(old==Q(5872578967643,6012138051253)<new<1,'strict')
need(len(types(s))==3 and types(s)==types(read('sources/Low.lean')),'statement bytes')
need(digest('sources/Low.lean')=='af0ac30312110c8f2e1d8963a3c44f8d3045f458e0edfc6b521a90c7d5f7f9c5','template')
spec=read('sources/CandidateSpec.lean')
for name,q in [('currentRecordKappa',old),('candidateKappa',new)]:
    need(f'def {name} : ℝ := ({q.numerator} : ℝ) / {q.denominator}' in spec,name)
need(m['summary'].endswith('\n\n> Automated posting by agentic team with human oversight.'),'notice')
need('—' not in read('candidate.json') and len(s.encode())<=2000000,'publication')
need('Apache-2.0' in s and all(k in s for k in ['NovaraX','ajp88','Yi Liu','Kristian Muri Knausgård']),'credits')
sections=list((root/'live/decoded').glob('chunk*.txt'))
need(len(sections)==11,'packet')
for text in [s,read('candidate.json')]+[f.read_text() for f in sections]:
    need(not re.search(
        r'\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide)\b'
        r'|/(?:home|Users)/|Door\s2|LV-\d|[S]OP-|github[_]pat_|ghp[_]\w{30}|job[T]oken|session\.json',
        text,
    ), 'public file audit')
table=get('marked_search_table.json')
rows=table['families']
r=rows[-1]
need(r['indices']==list(range(24)) and new==Q(int(r['exact_num']),int(r['exact_den'])),'rank')
need(new-old==Q(r['exact_margin']),'difference')
for row in rows:
    ids=row['indices']
    w=list(map(Q,row['weights']))
    t=Q(row['t'])
    d=[(1-t)*Q(table['moments'][i][0])-t*Q(table['moments'][i][1]) for i in ids]
    for i,x in zip(ids,d,strict=True):
        need(sum(Q(table['gram'][i][k])*y for k,y in zip(ids,w,strict=True))==x,'normal equations')
    q=Q(int(row['exact_num']),int(row['exact_den']))
    need(sum(x*y for x,y in zip(w,d,strict=True))+5*t/3-3*t*t/4==q<=new,'value')
print('All three signatures match byte for byte. Source, metadata and',len(rows),'exact families passed.')
if sys.argv[1:]==['--inputs']:
    sys.exit(0)
need(not sys.argv[1:],'unexpected argument')
for a,b in [('Solution.lean','single/Solution/Candidate.lean'),('sources/Low.lean','ref/Reference.lean'),
            ('sources/CandidateSpec.lean','spec/ChallengeDeps/CandidateSpec.lean')]:
    need(digest(a)==digest('.build/'+b),a)
for stage in ('spec','single','reference','fresh','export','check'):
    log=read('live/'+stage+'.log')
    need(log.endswith('RC=0\n'),stage)
build=read('live/single.log')
need(build.startswith(digest('Solution.lean')) and 'warning' not in build.lower() and
     'Build completed successfully' in build,'lake build')
need('replaying Solution.Candidate with --fresh' in read('live/fresh.log'),'fresh')
check=read('live/check.log')
for sig in ['Matched target declarations','riemannHypothesis','candidate_strict_improvement',
            'candidate_critical_line_bound','candidate_critical_line_bound_cumulative',
            'nanoda_bin 0.4.32','Lean default kernel accepts the solution']:
    need(sig in check,sig)
axioms=sorted(re.findall(r'^axiom ([A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*)',check,re.M))
need(axioms==['Classical.choice','Quot.sound','propext'],'axioms')
count=int(re.search(r'Checked (\d+) declarations with no errors',check)[1])
dry=get('live/dry-run.json')
need(dry['status']=='validated-locally' and dry['track']==board['track'] and dry['score']==m['score']
     and dry['sourceBytes']==len(s.encode()),'CLI')
exports={k:re.search(r'([0-9a-f]{64})  /build/'+k+r'\.ndjson',check)[1] for k in ['reference','solution']}
receipt = root / 'verification.json'
submission = get('verification.json').get('submission') if receipt.is_file() else None
info=dict(track=board['track'],sourceSha256=digest('Solution.lean'),metadataSha256=digest('candidate.json'),
          rhFoundationCommit=foundation,bound=str(new),previous=str(old),gain=str(new-old),axioms=axioms,
          declarations=count,exportSha256=exports,
          stageExitCodes=dict.fromkeys(('single','reference','fresh','export','check'),0),
          nanodaVersion='0.4.32',localExitCodes={k:0 for k in ['lake build','leanchecker --fresh',
          'leanexport','matchrunner','nanoda_bin','leanchecker --from-export']},dryRun=dry['status'],
          submitted=submission is not None)
if submission is not None:
    need(submission['id'] == m['id'], 'submission ID')
    info['submission'] = submission
receipt.write_text(json.dumps(info,indent=2)+'\n')
print('Linked kernel checks passed.',count,'declarations.',axioms)
