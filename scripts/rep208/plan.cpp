// Step REP208: plans for Cleap/Bridge/REP208Sets.lean, which shows that no table for six fields has some words and lacks two lists.
//
//     g++ -O2 -o /tmp/plan208 scripts/rep208/plan.cpp      # scripts/rep208/lessons.py runs it: /tmp/plan208 LIMIT < LESSONS
//
// A lesson is a line: its number, how many words the table has, their numbers, and two lists, with "?" before a list in any order. The answer
// is the number, how many parts the plan has (-1 if none was found), how many steps, and the plan. Nothing in Lean relies on this.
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
void count_(Sides&R,const VS&c){ V n(N,0); V m(N,0); for(auto&q:c){ m[id[q]]++; for(int d:asks[id[q]]) n[d]++; }
  for(int d=0;d<N;d++){ R.up[d]+=n[d]>0; R.low[d]+=n[d]==(int)c.size(); if(m[d]==(int)c.size()) R.shut[d]=1; } }
struct Plan{ int kind=0,n=0; V cs; shared_ptr<Plan> a,b; };
typedef shared_ptr<Plan> PP; long leaves,steps; bool failed; St base; V known;
PP leaf(const VS&P,const VS&Q){ Sides R{V(N,1),V(N,1),vector<char>(N,0)}; count_(R,P); count_(R,Q); auto p=make_shared<Plan>();
  for(int w:known) if(R.shut[w]) return p;
  for(int d=1;d<N;d++) if(base.load[d]>R.up[d]&&R.up[d]<3) return p; // too many known words
  return refute(R,base,p->cs)?p:nullptr; }
int cut(const VS&c){ size_t k=0; while(all_of(c.begin(),c.end(),[&](const S&q){return q[k]==c[0][k];})) k++;
  // the first letter that differs: half of the kinds
  vector<size_t> at; for(size_t i=1;i<c.size();i++) if(c[i][k]!=c[i-1][k]) at.push_back(i); return at[(at.size()-1)/2]; }
PP go(const VS&P,const VS&Q){ if(failed) return nullptr;
  if(PP p=leaf(P,Q)) { leaves++; steps+=p->cs.size(); return p; }
  if(P.size()==1&&Q.size()==1){ failed=true; return nullptr; }
  auto part=[&](bool first){ const VS&c=first?P:Q; int n=cut(c); return array<VS,2>{VS(c.begin(),c.begin()+n),VS(c.begin()+n,c.end())}; };
  auto good=[&](bool first){ if((first?P:Q).size()==1) return -1; int g=0; for(auto&x:part(first)) g+=leaf(first?x:P,first?Q:x)!=nullptr; return g; };
  bool first=good(true)>=good(false); auto h=part(first); auto p=make_shared<Plan>(); p->kind=first?1:2; p->n=h[0].size();
  p->a=go(first?h[0]:P,first?Q:h[0]); p->b=go(first?h[1]:P,first?Q:h[1]); return p; }
void show(const Plan&p){ if(!p.kind){ printf("(.go ["); for(size_t i=0;i<p.cs.size();i++) printf(i?", %d":"%d",p.cs[i]); printf("])"); return; }
  printf(p.kind==1?"(.left %d ":"(.right %d ",p.n); show(*p.a); printf(" "); show(*p.b); printf(")"); }
int main(int ac,char**av){ LIM=atol(av[1]);
  function<void(S)> g=[&](S w){ id[w]=W.size(); W.push_back(w); for(char c='0';c<'6';c++) if(w.find(c)==S::npos) g(w+c); }; g(""); N=W.size();
  cand.resize(N); asks.resize(N);
  for(int d=1;d<N;d++){ S u=W[d].substr(1); cand[d].push_back(id[u]); for(size_t i=0;i<=u.size();i++) cand[d].push_back(id[u.substr(0,i)+W[d][0]+u.substr(i)]); for(int w:cand[d]) asks[w].push_back(d); }
  int i,n; while(cin>>i>>n){ known.assign(n,0); base=St{vector<signed char>(N,0),vector<char>(N,0)}; for(int&w:known){ cin>>w; base=add(base,w); }
    VS ch[2]; for(auto&c:ch){ S w; cin>>w; if(w[0]=='?'){ S p=w.substr(1); do c.push_back(p); while(next_permutation(p.begin(),p.end())); } else c.push_back(w); }
    leaves=steps=0; failed=false; PP p=go(ch[0],ch[1]); printf("%d %ld %ld ",i,failed?-1:leaves,steps); if(!failed) show(*p); puts(""); fflush(stdout); } }
