// Step REP222: plans for Cleap/Bridge/REP222Many.lean, which shows that no table for six fields has some words and lacks some lists. Step
// REP208's program, for any number of lists.
//
//     g++ -O2 -o /tmp/plan222 scripts/rep222/plan.cpp      # scripts/rep222/write.py runs it: /tmp/plan222 LIMIT < LESSONS
//
// A lesson is a line: its number, how many words the table has, their numbers, how many lists, and the lists, with "?" before a list in any
// order. The answer is the number, how many parts the plan has (-1 if none was found), how many steps, and the plan. Nothing in Lean relies
// on this.
#include <bits/stdc++.h>
using namespace std; typedef string S; typedef vector<int> V; typedef vector<S> VS;
map<S,int> id; VS W; vector<V> cand, asks; // for a demand (its word m::u): the words that serve it; for a word: its demands
int N; long LIM;
struct St{ vector<signed char> load; vector<char> in; };
struct Sides{ V up, low; vector<char> shut; };
bool free_(const Sides&R,const St&s,int w){ if(s.in[w]||R.shut[w]) return false; for(int d:asks[w]) if(s.load[d]>=R.up[d]) return false; return true; }
St add(const St&s,int w){ St t=s; t.in[w]=1; for(int d:asks[w]) t.load[d]++; return t; }
bool refute(const Sides&R,const St&s,V&out){
  int best=-1,bc=99;
  for(int d=1;d<N&&bc;d++) if(s.load[d]<R.low[d]){ int c=0; for(int w:cand[d]) c+=free_(R,s,w); if(c<bc){bc=c;best=d;} }
  if(best<0||(long)out.size()>=LIM) return false;
  out.push_back(best);
  for(int w:cand[best]) if(free_(R,s,w)&&!refute(R,add(s,w),out)) return false;
  return true; }
// Three lists or more that may serve a demand say nothing about its room, and more than two that surely do count as two.
void count_(Sides&R,const VS&c){ V n(N,0),m(N,0); for(auto&q:c){ m[id[q]]++; for(int d:asks[id[q]]) n[d]++; }
  for(int d=0;d<N;d++){ R.up[d]+=n[d]>0; R.low[d]+=n[d]==(int)c.size(); if(m[d]==(int)c.size()) R.shut[d]=1; } }
struct Plan{ int set=-1,n=0; V cs; shared_ptr<Plan> a,b; };
typedef shared_ptr<Plan> PP; typedef vector<VS> Sets; long leaves,steps; bool failed; St base; V known;
PP leaf(const Sets&P){ Sides R{V(N,1),V(N,1),vector<char>(N,0)}; for(auto&c:P) count_(R,c); auto p=make_shared<Plan>();
  for(int d=0;d<N;d++){ if(R.up[d]>3) R.up[d]=99; R.low[d]=min(R.low[d],3); }
  for(int w:known) if(R.shut[w]) return p;
  for(int d=1;d<N;d++) if(base.load[d]>R.up[d]&&R.up[d]<3) return p; // too many known words
  return refute(R,base,p->cs)?p:nullptr; }
int cut(const VS&c){ size_t k=0; while(all_of(c.begin(),c.end(),[&](const S&q){return q[k]==c[0][k];})) k++;
  // the first letter that differs: half of the kinds
  vector<size_t> at; for(size_t i=1;i<c.size();i++) if(c[i][k]!=c[i-1][k]) at.push_back(i); return at[(at.size()-1)/2]; }
array<Sets,2> halves(const Sets&P,int j){ int n=cut(P[j]); array<Sets,2> h{P,P}; h[0][j].resize(n); h[1][j].erase(h[1][j].begin(),h[1][j].begin()+n); return h; }
PP go(const Sets&P){ if(failed) return nullptr;
  if(PP p=leaf(P)) { leaves++; steps+=p->cs.size(); return p; }
  int best=-1,most=-1; for(int j=0;j<(int)P.size();j++) if(P[j].size()>1){ int g=0; for(auto&h:halves(P,j)) g+=leaf(h)!=nullptr; if(g>most){ most=g; best=j; } }
  if(best<0){ failed=true; return nullptr; }
  auto h=halves(P,best); auto p=make_shared<Plan>(); p->set=best; p->n=h[0][best].size(); p->a=go(h[0]); p->b=go(h[1]); return p; }
void show(const Plan&p){ if(p.set<0){ printf("(.go ["); for(size_t i=0;i<p.cs.size();i++) printf(i?", %d":"%d",p.cs[i]); printf("])"); return; }
  printf("(.cut %d %d ",p.set,p.n); show(*p.a); printf(" "); show(*p.b); printf(")"); }
int main(int ac,char**av){ LIM=atol(av[1]);
  function<void(S)> g=[&](S w){ id[w]=W.size(); W.push_back(w); for(char c='0';c<'6';c++) if(w.find(c)==S::npos) g(w+c); }; g(""); N=W.size();
  cand.resize(N); asks.resize(N);
  for(int d=1;d<N;d++){ S u=W[d].substr(1); cand[d].push_back(id[u]); for(size_t i=0;i<=u.size();i++) cand[d].push_back(id[u.substr(0,i)+W[d][0]+u.substr(i)]); for(int w:cand[d]) asks[w].push_back(d); }
  int i,n,k; while(cin>>i>>n){ known.assign(n,0); base=St{vector<signed char>(N,0),vector<char>(N,0)}; for(int&w:known){ cin>>w; base=add(base,w); }
    cin>>k; Sets ch(k); for(auto&c:ch){ S w; cin>>w; if(w[0]=='?'){ S p=w.substr(1); do c.push_back(p); while(next_permutation(p.begin(),p.end())); } else c.push_back(w); }
    leaves=steps=0; failed=false; PP p=go(ch); printf("%d %ld %ld ",i,failed?-1:leaves,steps); if(!failed) show(*p); puts(""); fflush(stdout); } }
