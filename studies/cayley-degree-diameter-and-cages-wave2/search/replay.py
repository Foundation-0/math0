"""Optional replay of the Cayley discovery searches in a local temporary directory."""
from pathlib import Path
import os
import subprocess
import shutil
import sys
from tempfile import TemporaryDirectory
from concurrent.futures import ThreadPoolExecutor

here=Path(__file__).resolve().parent
root=here.parent

def replay(folder,kind):
    for name in ('search','sources','cosets','.work'):
        (folder/name).mkdir()
    for pattern in ('*.cpp','*.py','*.sh','*.g'):
        for file in here.glob(pattern):shutil.copy(file,folder/'search')
    for name in ('sources/tables.json','cosets/groups.py'):shutil.copy(root/name,folder/name)
    env=dict(os.environ,TMPDIR=str(folder/'.work'),PYTHONDONTWRITEBYTECODE='1')
    def execute(cmd,output=None,input_path=None,errors=None):
        data=(folder/input_path).read_bytes() if input_path else None
        proc=subprocess.run(cmd,cwd=folder,env=env,input=data,capture_output=True)
        if proc.returncode or (not errors and proc.stderr):raise RuntimeError((cmd,proc.returncode,proc.stderr[:500]))
        if output:(folder/output).write_bytes(proc.stdout)
        if errors:(folder/errors).write_bytes(proc.stderr)
    def compile_one(name):
        execute(['g++','-O3','-march=native','-std=c++17','search/'+name+'.cpp','-o','.work/'+name])
    def shell(name):execute(['bash','search/'+name+'.sh'])
    if kind=='grid':
        for name in ('allcells','resolve'):compile_one(name)
        execute([sys.executable,'-I','-B','search/targets.py'],'.work/input')
        execute(['.work/allcells'],'search/allcells.csv','.work/input','search/allcells.review')
        execute(['.work/resolve'],'search/resolved.csv','search/allcells.review')
    elif kind=='groups':
        for name in ('sweep','extended','voltage','big'):shell(name)
    elif kind=='small':
        compile_one('sweep')
        execute([sys.executable,'-I','-B','search/families.py','base'],'.work/base')
        for name in ('small','selected'):shell(name)
        for name,out in [('decode','sg300'),('conder','conder')]:
            execute([env.get('GAP','gap'),'-q','-A','-b','search/'+name+'.g'],'search/'+out+'.txt')
    elif kind=='prime':
        shell('prime')
        for name in ('orbits','product','fixed','order3'):compile_one(name)
        def task(spec):
            args,log=spec
            execute(['.work/'+args[0]]+list(map(str,args[1:])),'search/'+log+'.txt')
        jobs=[(('order3',),'order3'),(('orbits',31,4,8,1200000),'orbits')]
        jobs+=[(('fixed',i,1800000,352),'fixed'+str(i)) for i in (1,2)]
        jobs+=[(('product',i,450000),'prod'+str(i)) for i in range(5)]
        with ThreadPoolExecutor(max_workers=3) as pool:list(pool.map(task,jobs))
    else:raise ValueError('choose grid, groups, small or prime')
    count=0
    for file in (folder/'search').iterdir():
        if file.suffix in ('.txt','.csv','.review'):
            if file.read_bytes()!=(here/file.name).read_bytes():raise ValueError('different ledger '+file.name)
            count+=1
    if not count:raise ValueError('empty replay')
    print(kind,count,'ledgers identical')

if __name__=='__main__':
    for kind in sys.argv[1:] or ['grid','groups','prime','small']:
        with TemporaryDirectory(dir=here) as f:replay(Path(f),kind)
