// Heuristic one-point exchanges for the cap-four orchard search.
// Run: ./exchange bound steps seed < input
// Input: n followed by n projective triples. Coordinates must lie in
// [-bound,bound]. Normalize each triple to primitive integers with
// first nonzero entry positive. Lines of five or more are forbidden.
// Each output record is a new best visited score R/6, step, and set.
// This tool does not check cubic supports. Use verify-orchards.py
// for the independent enumeration on the configurations in the paper.
#include <algorithm>
#include <array>
#include <bitset>
#include <charconv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <string_view>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <vector>
using namespace std;
using P = array<int,3>;
P primitive(P a) {
    int d = gcd(gcd(a[0],a[1]),a[2]);
    if (!d) return a;
    for (int u : a) if (u) {
        if (u<0) d = -d;
        break;
    }
    for (auto& u : a) u /= d;
    return a;
}
P join(P a,P b) {
    return primitive({a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]});
}
using Data = bitset<128>;
bool read_num(const char *arg, int& out) {
    string_view s(arg);
    auto result = from_chars(s.data(), s.data() + s.size(), out);
    return result.ec == errc{} && result.ptr == s.data() + s.size();
}
struct Pick {
    int v,i,score;
};
int main(int argc,char** argv) {
    int d,steps,s,n;
    if (argc!=4 || !read_num(argv[1],d) || !read_num(argv[2],steps) ||
        !read_num(argv[3],s) || d<2 || d>16 || steps<0 || steps>10000000 ||
        !(cin>>n) || n<4 || n>128) {
        cerr << "Expected bound (2..16), steps (0..10000000), seed and 4..128 input points.\n";
        return 2;
    }
    mt19937 gen(s);
    vector<P> box,A(n);
    for (int x=-d;x<=d;x++) for (int y=-d;y<=d;y++) for (int z=-d;z<=d;z++) {
        P q={x,y,z};
        if ((x||y||z) && primitive(q)==q) box.push_back(q);
    }
    for (auto& v:A) {
        if(!(cin>>v[0]>>v[1]>>v[2])) return 2;
        if(!binary_search(box.begin(),box.end(),v)) return 2;
    }
    int m=box.size(), best=-1;
    vector<Data> store;
    vector<vector<int>> edges(m);
    set<vector<P>> history;
    for (int t=0;t<=steps;t++) {
        map<P,Data> pairs;
        set<P> present(A.begin(),A.end());
        for (int i=0;i<n;i++) for (int j=0;j<i;j++) {
            auto& e=pairs[join(A[i],A[j])];
            e.set(i);e.set(j);
        }
        if (int(present.size())!=n) { cerr << "Repeated input point.\n"; return 2; }
        for (auto& v:edges) v.clear();
        store.clear();
        vector<int> degree(n);
        int score=0;
        for(auto& it:pairs) {
            const P& k=it.first;
            auto& w=it.second;
            int size = w.count();
            if (size>4) { cerr << "Line cap exceeded.\n"; return 2; }
            if (size>2) {
                for (int i=0;i<n;i++) degree[i]+=w.test(i);
                score+=size-2;
            }
            int label=store.size();
            store.push_back(w);
            for (int i=0;i<m;i++) {
                const P& v=box[i];
                if(k[0]*v[0]+k[1]*v[1]+k[2]*v[2]==0) edges[i].push_back(label);
            }
        }
        if (score>best) {
            best=score;
            printf("score %d step %d",score,t);
            for(auto& a:A) printf(" %d,%d,%d",a[0],a[1],a[2]);
            puts("");fflush(stdout);
        }
        if (t==steps) break;
        vector<P> state=A;
        sort(state.begin(),state.end());
        history.insert(state);
        // A new point on a full line forces the removal to be
        // there. Two such lines cannot be repaired with one deletion.
        vector<Pick> choices;
        int mv=-1000;
        for (int v=0;v<m;v++) {
            const auto& w=edges[v];
            if (present.count(box[v])) continue;
            Data ordinary;
            int k=0;
            Data need;
            for (int e:w) {
                const auto& r=store[e];
                if (r.count()==4) {
                    if (need.any()) { k=-1000; break; }
                    need=r;
                } else if (r.count()==2) ordinary |= r;
                k++;
            }
            if(k<0) continue;
            for (int i=0;i<n;i++) {
                if (need.any() && !need.test(i)) continue;
                // Gain one per old secant through the new point and
                // lose one per rich line through the removed mark.
                // An ordinary line through both no longer contributes.
                int q=k-degree[i]-ordinary.test(i);
                if (q < -6) continue;
                mv=max(mv,q);
                choices.push_back({v,i,q});
            }
        }
        if (choices.empty()) break;
        // Randomize the near-best exchanges, avoiding revisits.
        // Floating-point arithmetic affects only the order of trials.
        vector<pair<double,int>> scores;
        for (int i=0;i<int(choices.size());i++) {
            const Pick& b=choices[i];
            if(b.score<mv-6) continue;
            double temp=.025+.31*(1.-double(t%60)/60);
            double u=(gen()+1.)/(mt19937::max()+2.);
            scores.emplace_back(-b.score+temp*log(-log(u)),i);
        }
        sort(scores.begin(),scores.end());
        bool moved=false;
        for(auto [k,j]:scores) {
            const auto& b=choices[j];
            auto old=A[b.i];
            A[b.i]=box[b.v];
            state=A;
            sort(state.begin(),state.end());
            if (!history.count(state)) { moved=true;break; }
            A[b.i]=old;
        }
        if(!moved) break;
    }
}
