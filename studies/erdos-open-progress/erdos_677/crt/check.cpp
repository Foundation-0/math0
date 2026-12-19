// Diagnostic harness. This includes the production implementation to exercise it.
#define main production_main
#include "search.cpp"
#undef main

// Trial division, optionally keep only prime powers up to cap.
u64 trial(u64 x,u64 cap) {
    u64 best=1;
    for(u64 p=2;p*p<=x;p++) if(x%p==0) {
        u64 q=1;
        while(x%p==0) {
            x/=p;q*=p;
            if(q<=cap) best=std::max(best,q);
        }
    }
    if(x<=cap) best=std::max(best,x);
    return best;
}
int main() {
    u64 tested=0, positive=0, direct=0, crt=0, total=0;
    for(u64 base: {8ull,1000000ull,9999998976ull,99999998976ull}) {
        int count=base==8?10000:1024;
        std::vector<u64> Q(count+PAD),R(count+PAD);
        chunk(base,count,powers(base+count+PAD),Q.data(),R.data());
        for(u64 z=0;z<Q.size();z++) {
            if(Q[z]!=trial(base+z,base+z)) return 2;
            tested++;
        }
    }
    // Force final tests by weakening the powers to divisors at most 37 or 1.
    // At least one is >=8, so one n cannot arise twice for k=8.
    for(u64 m=672;m<=2000;m++) {
        std::array<u64,9> A{};
        for(int i=1;i<=8;i++) A[i]=trial(m+i,37);
        u64 expected=0;
        for(u64 n=0;n+8<=m;n++) {
            bool ok=true;
            for(int h=1;h<=8;h++) {
                bool found=false;
                for(int j=1;j<=8;j++) if((n+j)%A[h]==0) {found=true;break;}
                if(!found) {ok=false;break;}
            }
            if(ok) expected++;
        }
        Stats st;
        search(m,8,A.data(),st);
        if(st.full!=expected || st.hits) {
            std::cerr<<"Mismatch at "<<m<<" expected "<<expected<<" trials "<<st.full<<" hits "<<st.hits<<std::endl;
            return 3;
        }
        std::sort(A.begin(),A.end());
        if(expected>0) {positive++; if(A[7]>16) crt++;else direct++;}
        total+=st.full;
    }
    if(crt<25||direct<25||total<25) return 4;
    std::cout<<"sieve_positions="<<tested<<" relaxed_blocks=1329 nonempty="<<positive
             <<" CRT="<<crt<<" direct="<<direct<<" unequal_LCM_tests="<<total<<" PASS\n";
}
