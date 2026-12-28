// Exact diagonal coefficients for double round robins.
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <memory>
#include <mutex>
#include <thread>
#include <string_view>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>
#include <gmpxx.h>

using Word = std::uint64_t;
using Wide = unsigned __int128;
using Scores = std::array<int, 12>;
using Big = mpz_class;

template<int K> using Count = std::conditional_t<(K <= 6), Word,
                              std::conditional_t<(K <= 9), Wide, Big>>;

static Big expand(Wide x) {
    Big z;
    mpz_import(z.get_mpz_t(), 1, 1, sizeof x, 0, 0, &x);
    return z;
}

// Sorted scores, smallest in the low seven bits. The spare bit in
// each lane lets one subtraction compare up to nine scores at once.
static Word insert_score(Word a, int x) {
    constexpr Word ones = 0x0102040810204081ULL;
    constexpr Word guard = ones * 64;
    int larger = std::popcount(((a | guard) - (x + 1) * ones) & guard);
    int used = (64 - std::countl_zero(a) + 6) / 7;
    // Zero scores also occupy slots. Store every score offset by one.
    int shift = (used - larger) * 7;
    Word low = (Word(1) << shift) - 1;
    return (a & low) | (Word(x) << shift) | ((a & ~low) << 7);
}

// Each panel holds sixteen distinct rows for the same tie pattern and
// pivot score. Zero weights mark unused lanes at the end of a list.
struct Panel {
    unsigned char cost[8][16]{};
    unsigned weight[16]{};
};
struct List {
    std::once_flag ready;
    std::vector<Panel> panels;
    int size=0;
};
struct Stats { Word misses[13]{}, hits[13]{}; };
thread_local Stats stats;
thread_local std::map<Scores,Big> large[13];

struct League {
    // Pair outcomes in ascending order of the pivot's points.
    static constexpr int own[] = {0,1,2,3,4,6};
    static constexpr int opp[] = {6,4,2,3,1,0};
    static constexpr int ways[] = {1,2,1,2,2,1};
    unsigned choose[42][10]{}, rows[12][70]{};
    int low[13]{};
    struct Cell { Word tag, extra; };
    std::unique_ptr<Word[]> small[7];
    std::unique_ptr<Cell[]> medium[10];
    std::unique_ptr<List[]> library;
    unsigned offset[10][10][64]{};

    explicit League(int n) {
        library=std::make_unique<List[]>(4*128*49);
        for (int i=0;i<42;++i) {
            choose[i][0]=1;
            for (int j=1;j<=std::min(i,9);++j)
                choose[i][j]=choose[i-1][j]+choose[i-1][j-1];
        }
        rows[0][0]=1;
        for (int i=1;i<n;++i)
            for (int j=0;j<=6*(i-1);++j)
                for (int v:own) rows[i][j+v]+=rows[i-1][j];
        for (int k=2;k<=std::min(9,n-1);++k) {
            low[k]=std::max(0,2*(n-1)-6*(n-k));
            int high=std::min(6*(k-1),3*(n-1));
            unsigned size=choose[high-low[k]+k][k];
            if (k<=6) small[k]=std::make_unique<Word[]>(size);
            else medium[k]=std::make_unique<Cell[]>(size);
            for (int i=0;i<k;++i)
                for (int j=low[k];j<=high;++j)
                    offset[k][i][j]=choose[j-low[k]+i][i+1];
        }
    }

    // One writer publishes the value. Other threads may compute the
    // same entry privately. No thread waits on a recursive dependency.
    template<int K> Count<K> cached(unsigned rank, const Scores& a) {
        auto& word = [&]() -> Word& {
            if constexpr (K<=6) return small[K][rank];
            else return medium[K][rank].tag;
        }();
        std::atomic_ref<Word> tag(word);
        Word v=tag.load(std::memory_order_acquire);
        if (v>=2) {
            ++stats.hits[K];
            if constexpr (K<=6) return v-2;
            else return (Wide(v-2)<<64) | medium[K][rank].extra;
        }
        ++stats.misses[K];
        bool owner=!v && tag.compare_exchange_strong(v,1);
        Count<K> value=solve<K>(a);
        if (owner) {
            if constexpr (K<=6) tag.store(value+2,std::memory_order_release);
            else {
                medium[K][rank].extra=Word(value);
                tag.store(Word(value>>64)+2,std::memory_order_release);
            }
        }
        return value;
    }

    template<int K> Count<K> lookup(Word packed) {
        if constexpr (K==1) return packed==1;
        unsigned rank=0;
        Scores a{};
        for (int i=0;i<K;++i) {
            a[i]=int(packed & 127)-1;
            packed>>=7;
            rank+=offset[K][i][a[i]];
        }
        return cached<K>(rank,a);
    }

    void generate(List& list,int m,int pattern,int score,int i,int prev,
                  int run,int rep,Word w,Scores& line) {
        bool tied=i && ((pattern>>(i-1))&1);
        run=tied?run+1:1;
        for (int j=tied?prev:0;j<6 && own[j]<=score;++j) {
            int rest=score-own[j];
            if (!rows[m-i-1][rest]) continue;
            line[i]=opp[j];
            int copies=tied && j==prev?rep+1:1;
            Word weight=w*ways[j]*run/copies;
            if (i+1<m) generate(list,m,pattern,rest,i+1,j,run,copies,weight,line);
            else {
                int lane=list.size++%16;
                if (!lane) list.panels.emplace_back();
                Panel& last=list.panels.back();
                for (int t=0;t<m;++t) last.cost[t][lane]=line[t];
                last.weight[lane]=weight;
            }
        }
    }

    template<int M> Count<M+1> batch(const int* b,int score) {
        int pattern=0;
        for (int i=1;i<M;++i) pattern|=(b[i]==b[i-1])<<(i-1);
        List& list=library[((M-5)*128+pattern)*49+score];
        std::call_once(list.ready,[&] {
            Scores line{};
            generate(list,M,pattern,score,0,0,0,0,1,line);
        });
        Count<M+1> sum=0;
        for (auto& panel:list.panels) {
            // Sort eight columns independently in each lane, padding with
            // a high value. The fixed network lets the compiler vectorise.
            int x[8][16];
            for (int i=0;i<8;++i)
                for (int j=0;j<16;++j)
                    x[i][j]=i<M?b[i]-panel.cost[i][j]:63;
            auto order=[&](int l,int r) {
                for (int j=0;j<16;++j) {
                    int p=x[l][j], q=x[r][j];
                    x[l][j]=std::min(p,q);
                    x[r][j]=std::max(p,q);
                }
            };
            order(0,2); order(1,3); order(4,6); order(5,7);
            order(0,4); order(1,5); order(2,6); order(3,7);
            order(0,1); order(2,3); order(4,5); order(6,7);
            order(2,4); order(3,5);
            order(1,4); order(3,6);
            order(1,2); order(3,4); order(5,6);
            unsigned ranks[16]{};
            for (int i=0;i<M;++i)
                for (int j=0;j<16;++j)
                    ranks[j]+=offset[M][i][x[i][j]&63];
            for (int j=0;j<16;++j) {
                if (x[0][j]<0 || x[M-1][j]>6*(M-1) || !panel.weight[j]) continue;
                Scores child{};
                for (int i=0;i<M;++i) child[i]=x[i][j];
                sum+=Count<M+1>(cached<M>(ranks[j],child))*panel.weight[j];
            }
        }
        return sum;
    }

    template<int K> Big sparse(const Scores& a) {
        auto [pos, fresh]=large[K].try_emplace(a);
        if (fresh) { ++stats.misses[K]; pos->second=solve<K>(a); }
        else ++stats.hits[K];
        return pos->second;
    }

    template<int K> Count<K> solve(const Scores& a) {
        if constexpr (K==1) return a[0]==0;
        else {
            constexpr int m=K-1;
            int wins=-2*K*m, least=0, most=0;
            for (int i=0;i<K;++i) {
                wins+=a[i];
                least+=std::max(0,(a[i]-2*m+1)/2);
                most+=a[i]/3;
            }
            if (wins<least || wins>most) return 0;
            bool front=rows[m][a[0]]<=rows[m][a[m]];
            if constexpr (m>=5 && m<=8)
                return batch<m>(a.data()+front,a[front?0:m]);
            Count<K> sum=0;
            Scores buf{};
            visit<K>(a.data()+front,0,a[front?0:m],0,0,0,1,0,buf,sum);
            return sum;
        }
    }

    // Equal requests form a block. Enumerate weakly increasing outcome
    // indices there, restoring permutations by the running multinomial.
    template<int K>
    void visit(const int* b,int i,int need,int prev,int run,int repeat,
               Word mult,Word code,Scores& buf,Count<K>& total) {
        constexpr int m=K-1;
        bool same=i && b[i]==b[i-1];
        run=same?run+1:1;
        for (int j=same?prev:0;j<6 && own[j]<=need;++j) {
            int rem=need-own[j];
            if (!rows[m-i-1][rem]) continue;
            int x=b[i]-opp[j];
            if (x<0 || x>6*(m-1)) continue;
            int copies=same && j==prev?repeat+1:1;
            Word w=mult*ways[j]*run/copies;
            Word next=0;
            if constexpr (m<=9) next=insert_score(code,x+1);
            else buf[i]=x;
            if (i+1<m)
                visit<K>(b,i+1,rem,j,run,copies,w,next,buf,total);
            else if constexpr (m>=10) {
                Scores sorted=buf;
                std::sort(sorted.begin(),sorted.begin()+m);
                total+=sparse<m>(sorted)*w;
            } else if constexpr (m==9) total+=expand(lookup<m>(next))*w;
            else total+=Count<K>(lookup<m>(next))*w;
        }
    }

    template<int K=12> Big diagonal(int n,int s) {
        if (n==K) {
            Scores a{};
            std::fill_n(a.begin(),K,s);
            auto v=solve<K>(a);
            if constexpr (K>=10) return v;
            else return expand(v);
        }
        if constexpr (K>1) return diagonal<K-1>(n,s);
        throw std::invalid_argument("expected a team count from 1 to 12");
    }
};

int main(int argc,char** argv) {
    if (argc<2 || argc>3) return 2;
    std::string_view workers=argc==3?argv[2]:"1";
    if (workers.size()!=1 || workers[0]<'1' || workers[0]>'4') return 2;
    int threads=workers[0]-'0';
    int n=0;
    const char* end=argv[1]+std::char_traits<char>::length(argv[1]);
    auto result=std::from_chars(argv[1],end,n);
    if (result.ec!=std::errc{} || result.ptr!=end || n<1 || n>12) return 2;
    League league(n);
    std::atomic<int> next{2*(n-1)};
    std::mutex output;
    Big total=0;
    Stats all;
    auto worker=[&] {
        for (int s=next++;s<=3*(n-1);s=next++) {
            Big value=league.diagonal(n,s);
            std::lock_guard guard(output);
            std::cout<<n<<" "<<s<<" "<<value<<std::endl;
            total+=value;
        }
        std::lock_guard guard(output);
        for (int k=2;k<n;++k) {
            all.misses[k]+=stats.misses[k];
            all.hits[k]+=stats.hits[k];
        }
    };
    std::vector<std::thread> pool;
    for (int t=1;t<threads;++t) pool.emplace_back(worker);
    worker();
    for (auto& thread:pool) thread.join();
    std::cout<<n<<" all "<<total<<std::endl;
    for (int k=2;k<n;++k)
        std::cerr<<n<<" "<<k<<" "<<all.misses[k]<<" "<<all.hits[k]<<"\n";
}
