// Grid-normalized necessary conditions for excision in W(11).
#include <algorithm>
#include <cstdlib>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
int delta[12][12],first[11],second[11],third[11],allowed[11],base[11];
int best=0;
U singles,pairs,triples,pruned;
void score(){
    ++triples;
    vector<int> bounds;
    for(int b=2;b<=10;b++){
        int possible=0;
        for(int t=1;t<=10;t++){
            int colors=31;
            for(int s=1;s<=10 && colors;s++)if(s!=t){
                int z=10-delta[s][t];
                colors &= ~(1<<((z-first[s])%5));
                colors &= ~(1<<((z+delta[b][0]-second[s])%5));
                colors &= ~(1<<((z+delta[b][1]-third[s])%5));
            }
            if(colors)possible++;
        }
        bounds.push_back(possible==10?10:min(possible,3));
    }
    sort(bounds.rbegin(),bounds.rend());
    int sum=0;
    for(int i=0;i<7;i++)sum+=bounds[i];
    if(sum>best){
        best=sum;
        cout<<"extra "<<sum<<"\n";
        for(auto r:{first,second,third}){
            for(int j=1;j<=10;j++)cout<<r[j]<<" ";
            cout<<"\n";
        }
    }
}
void choose_third(int t){
    if(t==11){score();return;}
    for(int mask=allowed[t];mask;mask&=mask-1){
        third[t]=__builtin_ctz(mask);
        choose_third(t+1);
    }
}
void choose_second(int s){
    if(s==11){++pairs;choose_third(1);return;}
    for(int mask=base[s];mask;mask&=mask-1){
        int y=__builtin_ctz(mask);
        second[s]=y;
        int save[11];
        copy_n(allowed,11,save);
        bool ok=true;
        for(int t=1;t<=10;t++)if(t!=s){
            allowed[t]&=~(1<<((10-delta[s][t]-y)%5));
            if(!allowed[t]){ok=false;break;}
        }
        if(ok)choose_second(s+1);
        copy_n(save,11,allowed);
    }
}
using Data=array<array<int,11>,11>;
U complete_pairs,branches;
bool extend(Data a,int demand,int slots){
    ++branches;
    if(demand<=0)return true;
    vector<pair<int,int>> option;
    for(int x=1;x<=10;x++){
        int w=0;
        for(int s=1;s<=10;s++)w+=(a[x][s]!=0);
        if(w)option.emplace_back(w==10?10:min(w,3),x);
    }
    sort(option.rbegin(),option.rend());
    int sum=0;
    for(int k=0;k<slots && k<int(option.size());k++)sum+=option[k].first;
    if(sum<demand)return false;
    auto [cap,x]=option.front();
    auto row=a[x];
    a[x].fill(0);
    auto place=[&](auto &rec,int s,int count,Data b)->bool{
        if(count==cap||s==11){
            if(!count || (count>3 && count!=10) || sum-cap+count<demand)return false;
            return extend(b,demand-count,slots-1);
        }
        if(row[s]){
            for(int colors=row[s];colors;colors&=colors-1){
                int color=__builtin_ctz(colors);
                Data c=b;
                for(int y=1;y<=10;y++)if(x!=y)
                    for(int t=1;t<=10;t++)if(s!=t)
                        c[y][t]&=~(1<<((10+delta[x][y]-delta[s][t]-color)%5));
                if(rec(rec,s+1,count+1,c))return true;
            }
        }
        return rec(rec,s+1,count,b);
    };
    if(place(place,1,0,a))return true;
    return extend(a,demand,slots);
}
void all_pairs(int s){
    if(s<11){
        for(int mask=base[s];mask;mask&=mask-1){
            second[s]=__builtin_ctz(mask);
            all_pairs(s+1);
        }
        return;
    }
    complete_pairs++;
    Data domain={};
    for(int x=1;x<=10;x++)for(int t=1;t<=10;t++){
        int colors=base[t];
        for(int i=1;i<=10;i++)if(i!=t)
            colors &= ~(1<<((10+delta[x][0]-delta[i][t]-second[i])%5));
        domain[x][t]=colors;
    }
    if(extend(domain,18,8)){
        cout<<"candidate"<<endl;
        exit(1);
    }
}

void choose_first(int s){
    if(s==11){
        ++singles;
        all_pairs(1);
        copy_n(base,11,allowed);
        choose_second(1);
        return;
    }
    for(int y=0;y<5;y++){
        first[s]=y;
        int save[11];
        copy_n(base,11,save);
        bool ok=true;
        for(int t=1;t<=10;t++)if(t!=s){
            base[t]&=~(1<<((10-delta[s][t]-y)%5));
            if(!base[t]){ok=false;break;}
        }
        if(ok)choose_first(s+1);
        else ++pruned;
        copy_n(save,11,base);
    }
}
int main(){
    int logs[11]={};
    for(int i=0,x=1;i<10;i++,x=x*2%11)logs[x]=i;
    for(int i=0;i<11;i++)for(int j=0;j<11;j++)delta[i][j]=2*logs[(i-j+11)%11]%5;
    fill_n(base,11,31);
    choose_first(1);
    cout<<"complete pairs "<<complete_pairs<<" nodes "<<branches<<endl;
    cout<<"surviving first rows "<<singles<<" pruned prefixes "<<pruned<<" pairs "<<pairs<<" triples "<<triples<<" best "<<best<<endl;
}
