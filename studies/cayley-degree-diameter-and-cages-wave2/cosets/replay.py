"""Run the bounded coset sweeps from this directory. No network needed."""
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess
import sys

BASE=Path(__file__).resolve().parent
BATCHES={'base':(100000,64,150,10000,0),
         'extra':(50000,32,60,3600,0),
         'exceptions':(300000,80,200,8500,0),
         'focusbase':(3500000,64,90,8500,1),
         'focusextra':(3500000,64,90,8500,1),
         'focusmore':(3500000,64,90,8500,1)}

def collect(src,dst):
    catalogue=['pass,group,order,subgroup_classes_seen']
    detail=['pass,undirected,d,D,tried_actions,scored_sets,stopped_rows,hits']
    grand=[0]*4
    for batch in BATCHES:
        entries=[]
        for f in src.glob(batch+'*.log'):
            for line in f.read_text().splitlines():
                if line.startswith('done '):
                    _,group,size,classes=line.split()
                    entries.append(f'{batch},{group},{size},{classes}')
        catalogue.extend(sorted(entries))
        totals=defaultdict(lambda:[0]*4)
        for f in src.glob(batch+'*.csv'):
            for line in f.read_text().splitlines():
                columns=line.split(',')
                typ,d,D,count,stop,miss=map(int,columns[5:])
                t=totals[typ,d,D]
                for i,num in enumerate((1,count,stop,int(miss==0))):
                    t[i]+=num
                    grand[i]+=num
        for key,v in sorted(totals.items()):
            detail.append(','.join(map(str,(batch,*key,*v))))
    (dst/'catalogue.csv').write_text('\n'.join(catalogue)+'\n')
    (dst/'coverage.csv').write_text('\n'.join(detail)+'\n')
    print('catalogue rows',len(catalogue)-1,'action tests, sets, stopped, hits',*grand)

def replay(tmp):
    env=dict(os.environ,TMPDIR=str(tmp))
    exe=tmp/'sweep'
    subprocess.run(['g++','-std=c++17','-O3','-march=native','-Wall','-Wextra','-Werror',
                    str(BASE/'sweep.cpp'),'-o',str(exe)],check=True,cwd=tmp,env=env)
    def run(batch):
        family=batch.removeprefix('focus')
        inputs=subprocess.check_output([sys.executable,'-I','-B',str(BASE/'groups.py'),family],cwd=tmp,env=env)
        folder=tmp/batch
        (folder/'work').mkdir(parents=True)
        with (tmp/(batch+'.csv')).open('wb') as data,(tmp/(batch+'.log')).open('wb') as log:
            subprocess.run([str(exe),'0','1',*map(str,BATCHES[batch])],input=inputs,stdout=data,stderr=log,
                           cwd=folder,env=env,check=True)
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(run,BATCHES))
    collect(tmp,tmp)
    for name in ('catalogue.csv','coverage.csv'):
        if (tmp/name).read_bytes()!=(BASE/name).read_bytes():
            raise ValueError('different search counts for '+name)

if __name__=='__main__':
    if sys.argv[1:]==['collect']:
        collect(BASE/'work',BASE)
    else:
        with TemporaryDirectory(dir=BASE) as name:
            replay(Path(name))
