// One block of the covering enumeration for plane cubics modulo a prime.
// Input: n, the minimum support L, a zero-based block index, then n triples.
// Output: distinct candidate supports from this block.
// Taking the union over blocks gives a cover of all real supports of size >= L.
// See the accompanying proof for the block-cover argument.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <set>
#include <vector>
using namespace std;

constexpr int p = 1000003;
constexpr int N = 128;
using I = int64_t;
using Cell = uint32_t;
using Row = array<Cell,10>;
using Table = array<Row,N>;
int n,L;
Cell inv[p];
array<Table,9> V;
int freq[p+1];
int order[N];
uint64_t leaves = 0;
set<vector<int>> large;

Cell mod(I a) {
    I b = a%p;
    return Cell(b<0 ? b+p : b);
}

bool zero(int d,int i) {
    for (int j=0;j<10-d;j++) if (V[d][i][j]) return false;
    return true;
}

void record(int d) {
    vector<int> supp;
    for (int i=0;i<n;i++) if (zero(d,i)) supp.push_back(i);
    if (int(supp.size())>=L) large.insert(supp);
}

// Quotient by a nonzero row. Drop pivot column c, substituting
// the last column in its place if c is not the last one.
bool project(int d,int a) {
    const auto& X = V[d];
    auto& Y = V[d+1];
    const Row& r = X[a];
    int c = 9-d;
    while (c>=0 && !r[c]) c--;
    if (c<0) return false;
    Row z;
    for (int j=0;j<9-d;j++) z[j] = I(r[j==c ? 9-d : j])*inv[r[c]]%p;
    for (int i=0;i<n;i++) {
        const auto& x = X[i];
        for (int j=0;j<9-d;j++)
            Y[i][j] = (I(p)*p+x[j==c ? 9-d : j]-I(x[c])*z[j])%p;
    }
    return true;
}

// The hyperplanes through a rank-eight flat are the directions
// of a two-dimensional quotient. A zero row lies on them all.
void directions() {
    leaves++;
    int key[N], zeros = 0, peak = 0;
    for (int i=0;i<n;i++) {
        auto x = V[8][i][0], y = V[8][i][1];
        if (!x && !y) {
            key[i] = -1;
            zeros++;
            continue;
        }
        int k = key[i] = x ? I(inv[x])*y%p : p;
        peak = max(peak,++freq[k]);
    }
    if (zeros+peak>=L) {
        if (!peak) record(8);
        for (int i=0;i<n;i++) if (key[i]>=0 && zeros+freq[key[i]]>=L) {
            vector<int> supp;
            for (int j=0;j<n;j++)
                if (key[j]==-1 || key[j]==key[i]) supp.push_back(j);
            large.insert(supp);
            freq[key[i]] = -N;
        }
    }
    for (int i=0;i<n;i++) if (key[i]>=0) freq[key[i]] = 0;
}

// Complete with arbitrary independent rows in increasing order.
// Record a flat even if no selected row extends it.
void extend(int d,int start) {
    if (d==8) { directions(); return; }
    record(d);
    for (int i=start;i<n;i++) if (project(d,i)) extend(d+1,i+1);
}

// At least eight members of a large support are in one block.
// Enumerate bases from that block until rank eight, or until its
// closure already has the required count and arbitrary extensions suffice.
void block(int d,int start,int end) {
    if (d==8) { directions(); return; }
    int inside = 0;
    for (int i=0;i<end;i++) if (zero(d,order[i])) inside++;
    if (inside>=8) { extend(d,0); return; }
    for (int i=start;i<end;i++) if (project(d,order[i])) block(d+1,i+1,end);
}

int main() {
    int index;
    if (scanf("%d%d%d",&n,&L,&index)!=3 || n<10 || n>N || L<10 || L>n) return 2;
    inv[1] = 1;
    for (int j=2;j<p;j++) inv[j] = p-I(p/j)*inv[p%j]%p;
    for (int j=1;j<p;j++) assert(I(j)*inv[j]%p==1);
    for (int i=0;i<n;i++) {
        int a,b,c;
        if (scanf("%d%d%d",&a,&b,&c)!=3) return 2;
        I x=mod(a), y=mod(b), z=mod(c);
        V[0][i]={mod(x*x*x),mod(y*y*y),mod(z*z*z),mod(x*x*y),mod(x*x*z),
                 mod(x*y*y),mod(y*y*z),mod(x*z*z),mod(y*z*z),mod(x*y*z)};
        order[i]=i;
    }
    int end = 0;
    if (L<=12) {
        if (index!=0) return 2;
        end = n;
    } else {
        const int cells = L==13 ? 8 : L==14 ? 4 : 2;
        if (index<0 || index>=2*(cells-1)) return 2;
        int mask=index/2+1;
        for (int i=0;i<n;i++) {
            int parity=0;
            for (int t=(i&mask);t;t&=t-1) parity^=1;
            if (parity==index%2) order[end++]=i;
        }
    }
    block(0,0,end);
    printf("p %d n %d L %d leaves %llu supports %zu\n",p,n,L,
           static_cast<unsigned long long>(leaves),large.size());
    for (const auto& a : large) {
        printf("%zu",a.size());
        for (int i : a) printf(" %d",i);
        putchar('\n');
    }
}
