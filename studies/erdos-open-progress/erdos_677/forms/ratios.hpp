vector<pair<int,int>> ratios(int k){
    vector<pair<int,int>> r{{1,1}};
    for(int p=2;p<k;p++){
        bool prime=true;
        for(int d=2;d<p;d++)if(!(p%d))prime=false;
        if(!prime)continue;
        int pk=p;
        while(pk*p<k)pk*=p;
        set<int> levels,delta;
        for(int n=0;n<pk;n++){
            int e=0;
            for(int q=p;q<=pk;q*=p)e+=(n+k)/q-n/q-1;
            levels.insert(e);
        }
        for(int x:levels)for(int y:levels)delta.insert(x-y);
        auto old=r;r.clear();
        for(int e:delta)for(auto [a,b]:old){
            for(int j=0;j<abs(e);j++)(e>0?a:b)*=p;
            r.emplace_back(a,b);
        }
    }
    erase_if(r,[](auto f){return f.first<=f.second;});sort(r.begin(),r.end());return r;
}
