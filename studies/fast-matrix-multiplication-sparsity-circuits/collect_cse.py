"""Collect improved addition circuits and their live comparators."""
from generate import emit
from catalogue import read,F,Path,re,json
from circuits import parselive
for src in sorted(Path('cse_search').glob('*_terms.json')):
    p=src.stem.split('_')[0]
    d=list(map(int,p.split('x')))
    s=json.loads((Path('sources/standard.json')).read_text())[p]
    print(p,s)
    line=next(x for x in (F/'docs/additions.md').read_text().splitlines() if '`'+p+'`' in x)
    base=F/re.search(r'\(\.\./(.*?)\)',line)[1]
    emit(('cse_'+p,'mm',d,read(base,d),None,parselive(json.loads(base.read_text())),'addition table'))
    g=json.loads((src.parent/(p+'.json')).read_text())
    t=json.loads(src.read_text())
    emit(('short_'+p,'mm',d,t,None,g,'addition chain search'))
