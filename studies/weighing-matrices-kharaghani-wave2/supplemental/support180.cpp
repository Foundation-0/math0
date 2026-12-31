// Specialize the shared C5-reflection lift to identical supports in all four words.
#define main original_reflection_driver
#include "../group/reflection.cpp"
#undef main

// c is missing on the axes, on the axes plus zero, or off zero.
bool missing(int i) {
    if (w==148) return i!=0;
    return (i%3==0 || i/3==0) && (w==160 || i!=0);
}

void enumerate(int r) {
    Class& table=dataRows[7][r];
    Row x{};
    x.kind=7;
    auto visit=[&](auto& self,int i,int sum,int norm,int free_count)->void{
        if(norm>90)return;
        if(i==9) {
            if(sum!=r)return;
            x.norm=norm;
            x.s=free_count;
            x.hash=0;
            for(int j=0;j<5;j++) x.hash+=cf[j]*dot(x.f,x.f,D[j]);
            table.index.emplace(x.hash,table.rows.size());
            table.rows.push_back(x);
            return;
        }
        int top=missing(i)?4:5;
        for(int y=-top;y<=top;y+=missing(i)?4:2) {
            x.f[i]=y;
            int t=(y>1)-(y< -1);
            x.a[i]=2*(y-5*t);
            x.b[i]=t?0:2;
            self(self,i+1,sum+y,norm+y*y,free_count+!t);
        }
    };
    visit(visit,0,0,0,0);
}

int main(int argc,char** argv) {
    if(argc!=2)return 2;
    w=stoi(argv[1]);
    if(w!=148&&w!=160&&w!=164)return 2;
    mt19937_64 randomizer(757861);
    for(int i=0;i<9;i++)for(int j=0;j<9;j++)plusTab[i][j]=add9(i,j);
    for(int i=0;i<5;i++)cf[i]=randomizer(),ca[i]=randomizer(),cb[i]=randomizer();
    vector<array<int,4>> options;
    bool built[14]={};
    const int odd=(w/4)%2;
    for(int a=odd;a<14;a+=2)for(int b=odd;b<14;b+=2)
    for(int c=odd;c<14;c+=2)for(int d=odd;d<14;d+=2) {
        if(a*a+b*b+c*c+d*d!=w)continue;
        array<int,4> vals={a,b,c,d};
        bool accept=true;
        for(int x:vals){
            if(!built[x])enumerate(x),built[x]=true;
            if(dataRows[7][x].rows.empty())accept=false;
        }
        if(accept)options.push_back(vals);
    }
    if(options.empty())return 2;
    for(int trial=1;trial<=1000000;trial++) {
        auto nums=options[randomizer()%options.size()];
        shuffle(nums.begin(),nums.end(),randomizer);
        array<Row*,4> rows;
        U h=cf[0]*w;
        int norm=0;
        for(int i=0;i<3;i++) {
            auto& v=dataRows[7][nums[i]].rows;
            rows[i]=&v[randomizer()%v.size()];
            h-=rows[i]->hash;
            norm+=rows[i]->norm;
        }
        if(norm>=w)continue;
        auto& fourth=dataRows[7][nums[3]];
        auto records=fourth.index.equal_range(h);
        for(auto it=records.first;it!=records.second;++it) {
            rows[3]=&fourth.rows[it->second];
            if(match(rows)) {
                cerr<<w<<" "<<trial<<" "<<joins<<" "<<probes<<endl;
                return 0;
            }
        }
    }
    return 1;
}
