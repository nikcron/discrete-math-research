#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <omp.h>
#include <vector>
using u64=std::uint64_t;
struct Form {
    unsigned A,B,C, firstExtra, secondExtra;
    std::vector<unsigned> res[12][12];
    Form(unsigned i,unsigned j,unsigned k){
        unsigned w[]={2,5,9};
        A=w[i];B=w[j];C=w[k];
        firstExtra=(i>j);secondExtra=(j>k);
        for(unsigned a=0;a<12;a++) for(unsigned b=0;b<12;b++)
            for(unsigned c=0;c<12;c++)
                if((A*a*a+B*b*b+C*c*c+a*b*c)%12==5)res[a][b].push_back(c);
    }
    void fill(u64 L,u64 R,std::vector<std::uint16_t>& f) const {
        const u64 low=L*12+5, high=(R-1)*12+5;
        for(u64 a=0;;a++) {
            u64 b=a+firstExtra, m=b+secondExtra;
            if(A*a*a+B*b*b+C*m*m+a*b*m>high)break;
            const auto &resA=res[a%12];
            for(;;b++) {
                m=b+secondExtra;
                u64 core=A*a*a+B*b*b, h=a*b;
                auto value=[&](u64 z) { return core+(h+C*z)*z; };
                if(value(m)>high)break;
                auto &rs=resA[b%12];
                if(rs.empty())continue;
                if(value(m)<low){
                    // The approximation only initializes the exact integer search.
                    u64 start=std::max(m,(u64)(2.0*(low-core)/(std::sqrt(double(h)*h+4.*C*(low-core))+h)));
                    while(start>m && value(start-1)>=low)--start;
                    while(value(start)<low)++start;
                    m=start;
                }
                const unsigned off=12-m%12;
                for(unsigned r:rs) {
                    const u64 c=m+(off+r)%12;
                    u64 idx=(value(c)-5)/12, step=h+C*(2*c+12);
                    for(;idx<R;idx+=step,step+=24*C) {
                        auto &u=f[idx-L];
                        if(++u==0)std::abort();
                    }
                }
            }
        }
    }
};
int main(int argc,char**argv){
    if(argc<3 ||argc>5){std::cerr<<"usage: scan first_n stop_exclusive [chunk] [rare_cutoff]\n";return 1;}
    const u64 lo=std::stoull(argv[1]),end=std::stoull(argv[2]);
    const unsigned block=argc>3?std::stoul(argv[3]):(1<<20);
    const unsigned cut=argc>4?std::stoul(argv[4]):2;
    if(lo>=end || end>1000000000000ULL || !block)return 1;
    std::vector<Form> forms;
    unsigned order[]={0,1,2};
    do{forms.emplace_back(order[0],order[1],order[2]);}while(std::next_permutation(order,order+3));
    const double t=omp_get_wtime();
    #pragma omp parallel for schedule(dynamic,1) ordered
    for(u64 L=lo;L<end;L+=block) {
        const u64 R=std::min(L+block,end);
        std::vector<std::uint16_t> f(R-L);
        for(auto &form:forms)form.fill(L,R,f);
        u64 sum=0,sq=0,checksum=0;
        unsigned mx=0,mn=65535;
        std::array<unsigned,11> counts{};
        std::vector<u64> rare;
        for(u64 i=0;i<f.size();i++) {
            const unsigned v=f[i];
            mx=std::max(mx,v);mn=std::min(mn,v);
            sum+=v;sq+=u64(v)*v;
            if(v<counts.size())++counts[v];
            if(v<=cut)rare.push_back(i+L);
            checksum=checksum*1000003ULL+v;
        }
        #pragma omp ordered
        {
            for(auto n:rare)std::cout<<"w "<<n<<" "<<f[n-L]<<"\n";
            std::cout<<"s "<<L<<" "<<R<<" "<<mn<<" "<<mx<<" "<<sum<<" "<<sq<<" "<<checksum;
            for(unsigned d:counts)std::cout<<" "<<d;
            std::cout<<std::endl;
        }
    }
    std::cerr<<end-lo<<" terms in "<<omp_get_wtime()-t<<" s\n";
}
