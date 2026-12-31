// Independent support enumeration and inversion of the linear inequalities.
#include <algorithm>
#include <array>
#include <map>
#include <vector>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <iterator>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>

using Z = std::int64_t;
using Index = std::tuple<int,int,int>;

static void require(bool value) {
    if (!value) throw std::runtime_error("invalid input or failed comparison");
}

// Parse the flat rows in the supplied, line-oriented JSON serialisation.
static std::array<int,5> interval(const std::string& line) {
    std::array<int,5> fields{};
    auto p = line.data()+5;
    auto end = line.data()+line.size();
    for (int i=0; i<5; ++i) {
        auto q = std::from_chars(p,end,fields[i]);
        require(q.ec == std::errc{} && fields[i]>0);
        p = q.ptr;
        if (i<4) {
            require(end-p>=2 && p[0]==',' && p[1]==' ');
            p+=2;
        }
    }
    require(p<end && *p==']' && (end-p==1 || (end-p==2 && p[1]==',')));
    return fields;
}

static void evaluate(std::ostream& out, int& accepted, int t, int b, int r, int lo, int hi) {
    require(t<=13 && b<=13 && t+b<=14 && r<=4 && r<t+b && lo<hi);
    const int D=2*t+b;
    Z volume=0, words=0;
    std::array<Z,5> boundary{}, grouped{};
    // A nonzero ternary coordinate has two choices. Sum over all supports.
    for (int mask=0;mask<(1<<(t+b));++mask) {
        int changes=0, trits=0;
        for (int i=0;i<t+b;++i) if ((mask>>i)&1) {
            ++changes;
            if (i<t) ++trits;
        }
        Z ways=Z(1)<<trits;
        words+=ways;
        if (changes<=r) volume+=ways;
        if (changes==r) boundary[trits]+=ways;
    }
    std::array<int,5> waste{};
    for (int i=0;i<=r;++i) {
        int incident=r+i;
        while (incident<D) incident+=r+1;
        waste[i]=incident-D;
        require(0<=waste[i] && waste[i]<=r);
        grouped[waste[i]]+=boundary[i];
    }
    // Consecutive right sides differ by the tail minus the surplus.
    // Checking every pivot therefore implements the maximum in Theorem 5.
    auto feasible = [&](Z count) {
        Z surplus=count*volume-words;
        if (surplus<0) return false;
        Z all=0;
        for(int j=1;j<=r;++j) all+=grouped[j];
        for (int m=1;m<=r;++m) {
            Z rhs=std::max<Z>(0,count*all-surplus);
            for (int j=1;j<=r;++j)
                rhs+=(std::min(j,m)-1)*std::max<Z>(0,count*grouped[j]-surplus);
            if (rhs>(D-r+m-1)*surplus) return false;
        }
        return true;
    };
    auto first = [&](auto pred) {
        Z low=0,high=words;
        require(!pred(low) && pred(high));
        while (high-low>1) {
            Z mid=(high+low)/2;
            (pred(mid)?high:low)=mid;
        }
        return high;
    };
    const Z prior = first(feasible);
    Z strongest=0, mass=0, factor=0;
    int arg=-1;
    for (int k=2*r;k>=0;--k) {
        Z W=0;
        for(int i=0;i<=r;++i) {
            int allowed=k+i;
            while (allowed>2*waste[i]) --allowed;
            W+=allowed*boundary[i];
        }
        Z C=2*(D-r+k);
        require(W<C*volume);
        auto possible = [&](Z m) {return m*W <= C*(m*volume-words);};
        Z need=first(possible);
        require(need<=hi && !possible(need-1) && possible(need));
        if (need>=strongest) {
            strongest=need;
            arg=k;
            mass=W;
            factor=C;
        }
    }
    if (strongest>lo && strongest>prior) {
        out<<t<<'\t'<<b<<'\t'<<r<<'\t'<<lo<<'\t'<<hi<<'\t'<<prior<<'\t'
           <<strongest<<'\t'<<arg<<'\t'<<volume<<'\t'<<mass<<'\t'<<factor<<'\n';
        ++accepted;
    }
}


using Values=std::vector<Z>;
using Fields=std::vector<std::string>;
using Wide=__int128_t;
struct Rule {
    Values rates;
    Fields pairs;
};
using Keys=std::array<int,5>;

static Fields tokens(const std::string& s,char sep) {
    Fields out;
    size_t i=0;
    do {
        size_t j=s.find(sep,i);
        out.push_back(s.substr(i,j-i));
        if(j==std::string::npos) break;
        i=j+1;
    } while(true);
    return out;
}
static Z number(const std::string& s) {
    Z x=0;
    require(s.size()<=16 && !s.empty());
    for (char c:s) {
        require('0'<=c && c<='9');
        x=x*10+(c-'0');
    }
    require(s==std::to_string(x));
    return x;
}
static std::string keyOf(int q,int n,int r) {
    return std::to_string(q)+"\t"+std::to_string(n)+"\t"+std::to_string(r)+"\t";
}
struct Forest {
    std::map<std::string,Rule> rules;
    explicit Forest(const char* path) {
        std::ifstream in(path);
        std::string s;
        std::getline(in,s);
        require(s=="q\tn\tR\tpath\tcosts\tleaves");
        while (std::getline(in,s)) {
            require(!in.eof());
            Fields f=tokens(s,'\t');
            require(f.size()==6);
            Rule node;
            for (const auto& part:tokens(f[4],',')) node.rates.push_back(number(part));
            if (f[5]!="-") node.pairs=tokens(f[5],',');
            require(rules.emplace(f[0]+"\t"+f[1]+"\t"+f[2]+"\t"+f[3],node).second);
        }
        require(rules.size()==272);
    }
    Values visit(const std::string& tag,int alphabet,int dim) {
        auto it=rules.find(tag);
        require(it!=rules.end() && alphabet>0 && dim>=3);
        Rule rule=it->second;
        rules.erase(it);
        Values w=rule.rates;
        require(w.size()==size_t(dim+1) && w[0]>0 && w[1]>0);
        int removed=0;
        for (Z need=w[0];need>0;need-=w[1],++removed) {
            int s=alphabet-removed;
            require(s>0 && removed<10);
            if (dim>=4) {
                require(rule.pairs.empty());
                Values u=visit(tag+std::to_string(removed),s,dim-1);
                require(s*u[0]>=need);
                u.push_back(0);
                for (int d=dim;d>=2;--d)
                    require(u[d-1]+(s-1)*u[d]<=w[d]);
            } else {
                require(size_t(removed)<rule.pairs.size());
                Fields pair=tokens(rule.pairs[removed],':');
                require(pair.size()==2);
                Wide lambda=number(pair[0]), intercept=number(pair[1]);
                require(lambda<=w[3] && 2*need+s*intercept<=2*lambda*s*s*s);
                // Fix the larger degree i. The deficit is affine in the
                // other degree, hence its maximum occurs at zero or i.
                Wide peak=0;
                for (int i=0;i<=s;++i) {
                    Wide one=3*lambda*s*i-2*Wide(w[2])*i;
                    Wide both=one+lambda*i*(3*s-4*i);
                    peak=std::max({one,both,peak});
                }
                require(peak==intercept);
            }
        }
        if (dim==3) require(rule.pairs.size()==size_t(removed));
        return w;
    }
};

static std::string checkUniform(const std::vector<Keys>& ref,const char* table,const char* tree) {
    require(ref.size()==11);
    Forest forest(tree);
    std::ostringstream text;
    text<<"q\tn\tR\ttable\tupper\tlower\tm\tnumerator\tdenominator\n";
    for (auto [q,n,r,lo,hi]:ref) {
        require(q>=7 && q<=16 && 3<=r && r<=5 && n>=r+1 && n<=10 && lo<hi);
        int m=r+1;
        auto prefix=keyOf(q,n,r);
        Values w=forest.visit(prefix+"r",q,m);
        std::vector<Wide> prices(w.begin(),w.end());
        Wide num=w[0];
        for (int j=m;j<n;++j) {
            num*=q;
            prices.push_back(0);
            for (int i=j+1;i>0;--i) prices[i]=prices[i]*(q-1)+prices[i-1];
            prices[0]*=q;
        }
        Wide den=prices[n-r];
        require(den>0 && den<INT64_MAX && num<INT64_MAX);
        Z lower=Z((num-1)/den+1);
        require(lower>lo && lower<=hi);
        text<<prefix<<lo<<'\t'<<hi<<'\t'<<lower<<'\t'<<m<<'\t'<<Z(num)<<'\t'<<Z(den)<<'\n';
    }
    std::ifstream in(table,std::ios::binary);
    std::string copy((std::istreambuf_iterator<char>(in)),{});
    require(copy==text.str() && forest.rules.empty());
    return copy;
}


int main(int argc,char** argv) try {
    require(argc==5);
    std::vector<Keys> ref;
    std::ifstream input(argv[1]), check(argv[2],std::ios::binary);
    require(input.good() && check.good());
    std::ostringstream result;
    result<<"t\tb\tR\ttable\tupper\tclassical\tlower\tk\tV\tW\tC\n";
    int n=0, claims=0;
    std::string line;
    Index previous{};
    while (std::getline(input,line)) {
        if (line.compare(0,7,"      [")==0) ref.push_back(interval(line.substr(2)));
        if (line.compare(0,5,"    [")!=0) continue;
        auto [t,b,r,l,h]=interval(line);
        Index idx{t,b,r};
        require(previous<idx);
        previous=idx;
        evaluate(result,claims,t,b,r,l,h);
        ++n;
    }
    require(n==260 && claims==53);
    std::string actual((std::istreambuf_iterator<char>(check)),{});
    require(result.str()==actual);
    const auto uniform=checkUniform(ref,argv[3],argv[4]);
    std::cout<<result.str()<<uniform;
    return 0;
} catch(const std::exception& e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}

