// Memory-bounded importance sampling for the upper integral.
// Sample arrivals as before, but thin paths with costly dense prefixes.
// Recount near-boundary paths with quad precision. Floating point only.
#define MOMENTS_LIBRARY
#include "moments.cpp"
#include <quadmath.h>
using S=__int128_t;
struct IntervalCount {
    S x[MX+2]={},tail[MX+2]={};
    static constexpr int shift=118;
    static constexpr S one=S(1)<<shift;
    int n;
    U visits=0;
    bool uncertain;
    template<bool check> U tally(int i,S y) {
        ++visits;
        constexpr S eps=check ? S(1)<<(shift-55) : 0;
        if(y < -eps || y>tail[i]+x[n]+eps)return 0;
        if(y<=x[n]-eps&&y>=tail[i]+eps)return 1ULL<<(n+1-i);
        if(i>n){uncertain=true; return 0;}
        U a=tally<check>(i+1,y);
        if(check&&uncertain)return 0;
        return a+tally<check>(i+1,y-x[i]);
    }
    template<bool quad> U count(int m,const F *u,const F*uniform) {
        n=m; tail[n+1]=0;uncertain=false;
        if(quad){
            __float128 h=0;
            for(int i=1;i<=n;++i){
                h-=logq((__float128)uniform[i]);
                x[i]=(S)(ldexpq(exp2q(-h),shift)+.5Q);
            }
        } else {
            for(int i=1;i<=n;++i)x[i]=(S)ldexpl(exp2l(-u[i]),shift);
        }
        for(int i=n;i>=1;i--)tail[i]=tail[i+1]+x[i];
        return tally<!quad>(1,one);
    }
};
int main(int argc,char **argv){
    if(argc!=8){fprintf(stderr,"usage: upper U|T length trials seed threads threshold slope\n");return 2;}
    const char mode=argv[1][0];const int n=atoi(argv[2]),threads=atoi(argv[5]);const U trials=atoll(argv[3]),seed=atoll(argv[4]);
    const F cut=atof(argv[6]),slope=atof(argv[7]);
    if(n<1||n>MX||trials<2||threads<=0||threads>12||cut<0||slope<0||slope>0.6)return 2;
    vector<Acc>sums(threads);
    U rechecked=0,visits=0,calls=0;
    double start=omp_get_wtime();
    #pragma omp parallel num_threads(threads) reduction(+:rechecked,visits,calls)
    {
        const int tid=omp_get_thread_num();
        mt19937_64 rng(seed+0x9e3779b97f4a7c15ULL*(tid+1));
        mt19937_64 aux(seed+0xd0ee89a1fe3c24faULL*(tid+1));
        IntervalCount h;Acc &s=sums[tid];
        F u[MX+1]={},v[MX+1]={};
        #pragma omp for schedule(static)
        for(U trial=0;trial<trials;trial++){
            F D=0;
            for(int i=1;i<=n;i++){
                v[i]=ldexpl((F)(rng()>>1)+.5L,-63);
                u[i]=u[i-1]-logl(v[i]);
                D=max(D,i-u[i]);
            }
            if(u[n]>=n)continue;
            F q=exp2l(-slope*max(D-cut,0.L));
            if(ldexpl((F)(aux()>>1)+.5L,-63)>=q)continue;
            calls++;
            h.visits=0;
            U k=h.count<false>(n,u,v);
            if(h.uncertain){k=h.count<true>(n,u,v);rechecked++;}
            else if(mode=='T'&&k!=h.count<true>(n,u,v)){fprintf(stderr,"rounding mismatch\n");abort();}
            visits+=h.visits;
            s.maxvisits=max(s.maxvisits,h.visits);
            if(k)s.add((n-u[n])/q,u[n]-n+log2l(k));
        }
    }
    for(int i=1;i<threads;i++)sums[0].merge(sums[i]);
    Acc &s=sums[0];
    printf("%c %d %lu %lu %d %.3Lf %.3Lf %lu %lu %lu %lu %lu %.3f",mode,n,trials,seed,threads,cut,slope,s.nonzero,s.maxvisits,calls,rechecked,visits,omp_get_wtime()-start);
    for(int r=0;r<=2*R;r++){
        F a=s.a[r]/trials, se=sqrtl(max(0.L,s.sq[r]/trials-a*a)/(trials-1));
        printf(" %.10Lf %.10Lf",a,se);
    }
    puts("");
}
