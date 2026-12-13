// Independent enumeration of the same coefficients as scan.cpp.
// Conventions: partition by last *maximum*, loop the other pair in label
// order, determine the first maximum by binary search, and evaluate the
// original polynomial directly on every accepted triple.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <omp.h>
using U = std::uint64_t;
struct Range { U first,stop; unsigned cutoff; };
constexpr U a[3] = {2,5,9};

static void count(const Range& r, std::vector<std::uint16_t>& f, int k) {
    const int i = k==0 ? 1 : 0;
    const int j = k==2 ? 1 : 2;
    const U hi = (r.stop-1)*12+5, lo = r.first*12+5;
    std::array<std::array<std::vector<U>,12>,12> good{};
    for (U u=0; u<12; ++u) for (U v=0; v<12; ++v) for (U w=0; w<12; ++w) {
        const U t=a[i]*u*u+a[j]*v*v+a[k]*w*w+u*v*w;
        if(t%3==2 && t%4==1) good[u][v].push_back(w);
    }
    U bound=1;
    while(a[k]*bound*bound<=hi) bound*=2;
    for(U u=0; (a[k]+a[i])*u*u<=hi; ++u) {
        const auto& R=good[u%12];
        for(U v=0;; ++v) {
            U l=std::max(u+(i>k),v+(j>k)), h=bound;
            const U core=a[i]*u*u+a[j]*v*v;
            auto at = [&](U w) {return core+a[k]*w*w+u*v*w;};
            if(at(l)>hi) break;
            auto const& allowed=R[v%12];
            if(allowed.empty())continue;
            if(at(l)<lo) {
                while(l+1<h) {
                    const U m=(l+h)/2;
                    if(at(m)>=lo) h=m;
                    else l=m;
                }
                l=h;
            }
            for(U b:allowed) {
                U w=(l/12)*12+b;
                if(w<l)w+=12;
                for(;at(w)<=hi;w+=12) {
                    const U value=at(w);
                    if(value<lo || value%12!=5)std::abort();
                    if(++f[(value-5)/12-r.first]==0)std::abort();
                }
            }
        }
    }
}

int main(int argc, char **argv){
    U stop = argc>=2 ? std::stoull(argv[1]) : 1000000001ULL;
    U start = argc==3 ? std::stoull(argv[2]) : 0;
    if(start>=stop || start%(start<100000000?1000000:2500000)!=0)return 1;
    if(!stop || stop>1000000001ULL)return 1;
    const double t=omp_get_wtime();
    std::vector<Range> blocks;
    for(U low=start;low<stop;){
        bool early=low<100000000;
        U high=std::min<U>(low+(early?1000000:2500000),stop);
        blocks.push_back({low,high,early?2u:6u});
        low=high;
    }
    #pragma omp parallel for schedule(dynamic,1) ordered
    for(unsigned b=0;b<blocks.size();++b){
        auto r=blocks[b];
        std::vector<std::uint16_t> f(r.stop-r.first);
        for(int k=0;k<3;++k)count(r,f,k);
        U s=0,h=0,ss=0,sizes[11]={};
        for(U v:f){
            s+=v;
            h=h*1000003+v;
            ss+=v*v;
            if(v<11)++sizes[v];
        }
        auto mm=std::minmax_element(f.begin(),f.end());
        #pragma omp ordered
        {
            for(U i=r.first;i<r.stop;++i)
                if(f[i-r.first]<=r.cutoff)
                    std::cout<<"w "<<i<<" "<<f[i-r.first]<<"\n";
            std::cout<<"s "<<r.first<<" "<<r.stop<<" "<<*mm.first<<" "<<*mm.second
                     <<" "<<s<<" "<<ss<<" "<<h;
            for(U z:sizes)std::cout<<" "<<z;
            std::cout<<std::endl;
        }
    }
    std::cerr<<(stop-start)<<" terms in "<<omp_get_wtime()-t<<" s\n";
}
