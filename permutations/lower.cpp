// Memory-bounded version of the lower integrals.  See the derivation in NOTES.md.
// This program is a floating point simulation.  It does not bound the limit error.
#define MOMENTS_LIBRARY
#include "moments.cpp"
#include <quadmath.h>
#include <complex>
#include <cstring>
using C=complex<F>;
const __float128 QL=0.693147180559945309417232121458176568Q;
const __float128 GE=0.577215664901532860606512090082402431Q;
struct Canonical {
    // All masks with bits after d random, and a uniformly chosen reachable
    // initial sum.  Use the representative with smallest bit mask.
    static constexpr int limit=32768;
    U bits[limit/64];
    unsigned short prefix[limit];
    int d,m,r;
    Z x[MX+1]={}, total[MX+1]={};
    U visits=0;
    void prepare(int n,const F*u,const F*uniform) {
        m=0;
        __float128 t=0;
        for(int i=1;i<=n;++i){
            if(u[i]<43)x[i]=lower_point(u[i]);
            else {
                if(t==0)for(int j=1;j<i;++j)t-=logq((__float128)uniform[j]);
                t-=logq((__float128)uniform[i]);
                __float128 z=expq(QL*t-GE);
                if(!(z<ldexpq(1.Q,119))){fprintf(stderr,"lower point overflow\n");abort();}
                x[i]=(Z)floorq(z+.5Q-1.Q/(24*z));
            }
            if(x[i]<=total[i-1])m=i;
            total[i]=total[i-1]+x[i];
        }
        // Beyond m every translate doubles the size, leaving tau unchanged.
        d=0;while(d<m&&total[d+1]<limit)d++;
        int w=int(total[d]/64)+1;
        memset(bits,0,w*sizeof(U));bits[0]=1;
        for(int i=1;i<=d;i++){
            int b=(int)x[i], l=b/64,k=b%64;
            for(int h=(int)(total[i]/64);h>=l;--h){
                U val=bits[h-l]<<k;
                if(k&&h>l)val|=bits[h-l-1]>>(64-k);
                bits[h]|=val;
            }
        }
        r=0;
        for(int i=0;i<w;++i){
            U s=bits[i];while(s){prefix[r++]=i*64+__builtin_ctzll(s);s&=s-1;}
        }
        assert(r>0);
    }
    bool reachable(int i,Z v){
        ++visits;
        if(v>total[i])return false;
        while(i>d){
            if(total[i]-v<v)v=total[i]-v;
            if(v>total[i-1])return false;
            if(v>=x[i]&&reachable(i-1,v-x[i]))return true;
            --i;
        }
        return (bits[v/64]>>(v%64))&1;
    }
    bool least(Z sum,U mask){
        for(int i=d+1;i<=m;++i,mask>>=1){
            if(mask&1){
                sum+=x[i];
                if(sum<=total[i-1]&&reachable(i-1,sum))return false;
            }
        }
        return true;
    }
    F base() const {return ldexpl(F(r),-d);}
    F cap() const {
        F q=base();
        for(int i=d+1;i<=m;++i)q=min(q,ldexpl((F)(1+total[i]),-i));
        return q;
    }
    template<class RNG> U failures(RNG&rng,int a){
        if(m==d)return 0;
        U j=0;
        uniform_int_distribution<unsigned> pick(0,r-1);
        while(a>0){
            U mask=rng();
            if(least(prefix[pick(rng)],mask))--a;
            else ++j;
        }
        return j;
    }
};
struct St {
    U nonzero=0,maxvisit=0,effort=0,maxfail=0;
    F acc[7]={}, acc2[7]={};
    void add(int i,F x){acc[i]+=x;acc2[i]+=x*x;}
    void merge(St &e){
        nonzero+=e.nonzero;maxvisit=max(maxvisit,e.maxvisit);
        effort+=e.effort;maxfail=max(maxfail,e.maxfail);
        for(int i=0;i<7;++i){acc[i]+=e.acc[i];acc2[i]+=e.acc2[i];}
    }
};
int main(int argc,char **argv){
    if(argc!=7){fprintf(stderr,"usage: lower L|P|T length trials seed threads r\n");return 2;}
    const char mode=argv[1][0]; const int n=atoi(argv[2]),threads=atoi(argv[5]),r=atoi(argv[6]);
    const U trials=atoll(argv[3]),seed=atoll(argv[4]);
    if(n<1||n>MX||trials<2||threads<=0||threads>12||r<80||
       ((mode=='T'||mode=='P')&&n>22))return 2;
    table();
    const C s(alpha,-2*PI/L);
    const int maxj=3000000;
    // At most 48 MB, immutable after initialization.
    vector<complex<double>> a(maxj+1);
    C w=1;
    a[0]=1;
    for(int j=1;j<=maxj;++j){
        w*=C(1)-s/F(r+j-1);
        a[j]=(complex<double>)w;
    }
    double start=omp_get_wtime();
    vector<St> sums(threads);
    #pragma omp parallel num_threads(threads)
    {
        const int tid=omp_get_thread_num();
        mt19937_64 rng(seed+0x9e3779b97f4a7c15ULL*(tid+1));
        mt19937_64 aux(seed+0xd0ee89a1fe3c24faULL*(tid+1));
        Distinct l;Canonical b;St &t=sums[tid];
        F u[MX+1]={},uniform[MX+1]={};
        #pragma omp for schedule(static)
        for(U trial=0;trial<trials;trial++){
            for(int i=1;i<=n;i++){
                uniform[i]=ldexpl((F)(rng()>>1)+.5L,-63);
                u[i]=u[i-1]-logl(uniform[i]);
            }
            if(mode!='T'&&u[n]<n)continue;
            b.visits=0;
            b.prepare(n,u,uniform);
            if(mode=='T'){
                U exact=l.count(n,u);
                U count=0;
                for(int i=0;i<b.r;++i)for(U mask=0;mask<(1ULL<<(b.m-b.d));++mask)
                    count+=b.least(b.prefix[i],mask);
                if((count<<(n-b.m))!=exact)abort();
                continue;
            }
            F factor=sqrtl(2/PI)*(log2l((F)b.x[n])-n);
            if(factor<=0)continue;
            F q=min(1.L, 4*powl(b.cap(),.65L));
            C v=0;
            if(ldexpl((F)(aux()>>1)+.5L,-63)<q){
                U j=b.failures(aux,r);
                t.maxfail=max(t.maxfail,j);
                t.maxvisit=max(t.maxvisit,b.visits);
                t.effort+=b.visits;
                C z=a[min(U(maxj),j)];
                for(U h=maxj;h<j;++h)z*=C(1)-s/F(r+h);
                v=z*exp(s*logl(b.base()))*(factor/q);
                ++t.nonzero;
            }
            t.add(0,v.real());t.add(1,v.imag());
            if(mode=='P'){
                C exact=exp(s*logl(ldexpl((F)l.count(n,u),-n)))*factor;
                t.add(2,exact.real());t.add(3,exact.imag());
                t.add(4,(v-exact).real());t.add(5,(v-exact).imag());
            }
            t.add(6,norm(v));
        }
    }
    for(int i=1;i<threads;i++)sums[0].merge(sums[i]);
    St &t=sums[0];
    printf("%c %d %lu %lu %d %d %lu %lu %lu %lu %.3f",mode,n,trials,seed,threads,r,
        t.nonzero,t.maxfail,t.maxvisit,t.effort,omp_get_wtime()-start);
    for(int i=0;i<7;++i){
        F x=t.acc[i]/trials, se=sqrtl(max(0.L,t.acc2[i]/trials-x*x)/(trials-1));
        printf(" %.10Lf %.10Lf",x,se);
    }
    puts("");
}
