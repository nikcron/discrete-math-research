// Finite-length simulations for Green & Sawhney, Propositions 1.3 and 1.4.
// These estimates are not certificates of their limits.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <set>
#include <vector>
#include <omp.h>
using namespace std;
using Z=__uint128_t;
using U=uint64_t;
using F=long double;
constexpr F L=0.693147180559945309417232121458176568L;
constexpr F euler=0.577215664901532860606512090082402431L;
constexpr F PI=3.14159265358979323846264338327950288L;
const F alpha=-logl(L)/L;
const int MX=55, R=6;
static F harmonic[4097];
void table(){for(int i=1;i<=4096;i++) harmonic[i]=harmonic[i-1]+1.L/i;}
Z lower_point(F t) {
    F h=t*L;
    if(h<=harmonic[4096])return lower_bound(harmonic+1,harmonic+4097,h)-harmonic;
    // Invert H_n = log(n+1/2)+gamma+1/(24(n+1/2)^2)+O(n^-4).
    F a=expl(h-euler);
    if(!(a<ldexpl(1.L,119))){fprintf(stderr,"lower point overflow\n");abort();}
    return (Z)floorl(a+.5L-1/(24*a));
}
struct Distinct {
    // At level j compute the cardinality of a union of translates of
    // the set of prefix sums. Split translates at disjoint spans.
    Z x[MX+1]={}, total[MX+1]={};
    U memo[MX+1]={};
    vector<Z> work[MX+1];
    vector<U> bits;
    U bitcount(int j,const Z*a,int n,int span){
        bits.assign(span/64+1,0);
        for(int i=0;i<n;++i){
            int d=(int)(a[i]-a[0]);
            bits[d/64]|=1ULL<<(d%64);
        }
        int upper=(int)(a[n-1]-a[0]);
        for(int i=1;i<=j;i++){
            int b=(int)x[i], l=b/64,r=b%64;
            upper+=b;
            for(int h=upper/64;h>=l;--h){
                U val=bits[h-l]<<r;
                if(r&&h>l)val|=bits[h-l-1]>>(64-r);
                bits[h]|=val;
            }
        }
        U ans=0; for(U v:bits)ans+=__builtin_popcountll(v);return ans;
    }
    U single(int j){
        if(!j)return 1;
        if(!memo[j]){
            if(x[j]>total[j-1])memo[j]=2*single(j-1);
            else {Z v[]={0,x[j]};memo[j]=many(j-1,v,2);}
        }
        return memo[j];
    }
    U many(int j,const Z*a,int n){
        if(!j)return n;
        if(n==1)return single(j);
        Z span=a[n-1]-a[0]+total[j];
        if(span<=1048575 && span<=((Z)n<<(j+4)))
            return bitcount(j,a,n,(int)span);
        U sum=0;
        for(int i=0,t;i<n;i=t){
            t=i+1;while(t<n&&a[t]-a[t-1]<=total[j])t++;
            if(t==i+1){sum+=single(j);continue;}
            auto &w=work[j];
            w.clear(); w.reserve(2*(t-i));
            int b=i,c=i;
            while(b<t||c<t){
                Z z;
                if(c==t||(b<t&&a[b]<a[c]+x[j]))z=a[b++];
                else {z=a[c++]+x[j]; if(b<t&&a[b]==z)b++;}
                w.push_back(z);
            }
            sum+=many(j-1,w.data(),(int)w.size());
        }
        return sum;
    }
    U count(int n,const F *u){
        for(int i=1;i<=n;++i){x[i]=lower_point(u[i]);total[i]=total[i-1]+x[i];memo[i]=0;}
        return single(n);
    }
};
struct Hits{
    // At entry, y is the distance from the partial sum to 1.
    F x[MX+2]={},tail[MX+2]={};
    int n;
    U visits;
    U tally(int i,F y){
        ++visits;
        if(y<0 || y>tail[i]+x[n])return 0;
        if(y<=x[n]&&y>=tail[i])return 1ULL<<(n+1-i);
        if(i>n)return 0;
        return tally(i+1,y)+tally(i+1,y-x[i]);
    }
    U count(int m,const F *u){
        visits=0;n=m;tail[n+1]=0;
        for(int i=n;i>=1;i--){x[i]=exp2l(-u[i]);tail[i]=tail[i+1]+x[i];}
        return tally(1,1);
    }
};
struct Acc {
    F a[2*R+1]={}, sq[2*R+1]={};
    U nonzero=0,maxvisits=0;
    void add(F factor,F lg) {
        nonzero++;
        F t=sqrtl(2/PI)*factor*exp2l(lg*alpha),tx=cosl(2*PI*lg),ty=-sinl(2*PI*lg);
        F zx=t,zy=0;
        a[0]+=t;sq[0]+=t*t;
        for(int r=1;r<=R;r++){
            F z=zx*tx-zy*ty;
            zy=zx*ty+zy*tx;zx=z;
            a[2*r-1]+=zx;sq[2*r-1]+=zx*zx;
            a[2*r]+=zy;sq[2*r]+=zy*zy;
        }
    }
    void merge(Acc &o){
        nonzero+=o.nonzero;maxvisits=max(maxvisits,o.maxvisits);
        for(int r=0;r<=2*R;r++){a[r]+=o.a[r];sq[r]+=o.sq[r];}
    }
};
#ifndef MOMENTS_LIBRARY
int main(int argc,char**argv){
    if(argc<6){fprintf(stderr,"usage: moments U|L|T length trials seed threads\n");return 2;}
    const char mode=argv[1][0];const int n=atoi(argv[2]),threads=atoi(argv[5]);const U trials=atoll(argv[3]),seed=atoll(argv[4]);
    if(n<1||n>MX||trials<2||threads<=0||threads>12||(mode=='T'&&n>22))return 2;
    table();
    vector<Acc> sums(threads);double start=omp_get_wtime();
    #pragma omp parallel num_threads(threads)
    {
        const int tid=omp_get_thread_num();
        mt19937_64 rng(seed+0x9e3779b97f4a7c15ULL*(tid+1));
        Distinct l;Hits h;Acc &s=sums[tid];
        F u[MX+1]={};
        #pragma omp for schedule(static)
        for(U trial=0;trial<trials;trial++){
            for(int i=1;i<=n;i++)u[i]=u[i-1]-logl(ldexpl((F)(rng()>>1)+.5L,-63));
            if(mode=='U'&&u[n]<n){
                U k=h.count(n,u);
                s.maxvisits=max(s.maxvisits,h.visits);
                if(k)s.add(n-u[n],u[n]-n+log2l(k));
            }else if(mode=='L'&&u[n]>n){
                F b=log2l((F)lower_point(u[n]))-n;
                if(b>0)s.add(b,log2l(l.count(n,u))-n);
            }else if(mode=='T'){
                U lc=l.count(n,u),hc=h.count(n,u), exact=0;
                vector<Z> v(1ULL<<n,0);vector<F> w(1ULL<<n,0);
                for(U k=1;k<(1ULL<<n);k++){
                    int i=__builtin_ctzll(k)+1;
                    v[k]=v[k&(k-1)]+l.x[i];w[k]=w[k&(k-1)]+h.x[i];
                    exact+=w[k]<=1&&w[k]>=1-h.x[n];
                }
                sort(v.begin(),v.end());
                if(exact!=hc||lc!=U(unique(v.begin(),v.end())-v.begin()))abort();
            }
        }
    }
    for(int i=1;i<threads;i++)sums[0].merge(sums[i]);
    Acc &s=sums[0];
    printf("%c %d %lu %lu %d %lu %lu %.3f",mode,n,trials,seed,threads,s.nonzero,s.maxvisits,omp_get_wtime()-start);
    for(int r=0;r<=2*R;r++){
        F a=s.a[r]/trials, se=sqrtl(max(0.L,s.sq[r]/trials-a*a)/(trials-1));
        printf(" %.10Lf %.10Lf",a,se);
    }
    puts("");
}
#endif
