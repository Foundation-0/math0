import schedule,sys,json
from pathlib import Path
from lift import evaluate
n=sys.argv[1]
code={'144':'144-18-10','132':'132-2-14','160':'160-32-10'}[n]
for seed in range(int(sys.argv[2]),int(sys.argv[3])):
    for i,r in enumerate(schedule.search(code,0,2,limit=12000,seed=seed)):
        f=Path('work')/(code+f'.s{seed}.{i}')
        f.write_text(json.dumps(r,separators=(',',':'))+'\n')
        score=[]
        for side in 'XZ':
            h,b=evaluate(code,str(f),side,7,False)
            score.append([len(b) if b else 8,h])
            if b:break
        print(f,score,flush=True)
