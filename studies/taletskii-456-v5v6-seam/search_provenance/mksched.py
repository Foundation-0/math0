import sys,pickle;sys.path.insert(0,'/tmp/talet')
def mk(path):
    r=pickle.load(open(path,'rb'));s=r['sol'];v=r['var'];out={}
    for i in r['pts']:
        d={c:s[js[i]] for c,js in r['integ'].items()}
        for k,j in v.items():
            if isinstance(k,tuple) and k[0]==i and k[1]=='F': d[(k[2],k[3])]=s[j]
        out[i]=d
    return out,r
if __name__=="__main__":
    o,r=mk(sys.argv[1]);print(r['theta'],r['ok'],r['worst'],len(o),len(o[r['pts'][0]]));pickle.dump(o,open(sys.argv[2],'wb'))
