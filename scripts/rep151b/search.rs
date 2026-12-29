//! Searches with several open absent lists. Input line: words | set ; set ; ...  A set is the numbers of the lists that it can be.
use std::io::{Read,Write};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
type Word = Vec<u8>;
const L: usize = 23;
type Bits = [u64; L];
struct Problem { row: Vec<Vec<usize>>, asks: Vec<Vec<usize>>, full: Vec<bool> }
struct Lists { set: Vec<Bits>, own: Vec<Bits>, part: Vec<Bits> }
#[derive(Clone)]
struct State { n: Vec<u8>, known: Vec<bool>, q: Bits }
fn and(a:&Bits,b:&Bits)->Bits{let mut r=*a;for i in 0..L{r[i]&=b[i]}r}
fn off(a:&Bits,b:&Bits)->Bits{let mut r=*a;for i in 0..L{r[i]&=!b[i]}r}
fn zero(a:&Bits)->bool{a.iter().all(|x|*x==0)}
fn count(a:&Bits)->u32{a.iter().map(|x|x.count_ones()).sum()}
impl Lists {
    fn dead(&self,q:&Bits)->bool{self.part.iter().any(|p|zero(&and(q,p)))}
    /// At least n lists serve d: None if impossible.
    fn need(&self,q:Bits,d:usize,n:u8)->Option<Bits>{
        if n==0 {return Some(q)}
        let c=self.part.iter().filter(|p|!zero(&and(&and(&q,p),&self.set[d]))).count();
        if c<n as usize {return None}
        if c>n as usize {return Some(q)}
        let mut r=q;
        for p in &self.part { if !zero(&and(&and(&q,p),&self.set[d])) { r=off(&r,&off(p,&self.set[d])) } }
        Some(r)
    }
}
impl Problem {
    fn new(k:u8)->Problem{
        fn grow(k:u8,w:&mut Word,out:&mut Vec<Word>){out.push(w.clone());for x in 0..k{if !w.contains(&x){w.push(x);grow(k,w,out);w.pop();}}}
        let mut words=vec![];grow(k,&mut vec![],&mut words);
        let number:std::collections::HashMap<Word,usize>=words.iter().cloned().zip(0..).collect();
        let k=words.len();let most=words.iter().map(|w|w.len()).max().unwrap();let mut p=Problem{row:vec![vec![];k],asks:vec![vec![];k],full:words.iter().map(|w|w.len()==most).collect()};
        for d in 1..k{let(m,u)=(words[d][0],&words[d][1..]);p.row[d].push(number[u]);
            for i in 0..=u.len(){let mut v=u.to_vec();v.insert(i,m);p.row[d].push(number[&v]);}
            for j in 0..p.row[d].len(){let v=p.row[d][j];p.asks[v].push(d);}}
        p}
    fn lists(&self,sets:&[Vec<usize>])->Lists{
        let k=self.row.len();let mut l=Lists{set:vec![[0;L];k],own:vec![[0;L];k],part:vec![]};let mut c=0;
        for s in sets{let mut p=[0;L];for &v in s{let mut b=[0;L];b[c/64]|=1u64<<(c%64);c+=1;for i in 0..L{p[i]|=b[i];l.own[v][i]|=b[i];}
            for &d in &self.asks[v]{for i in 0..L{l.set[d][i]|=b[i]}}}l.part.push(p);}
        l}
    fn left(&self,l:&Lists,s:&State,q:Bits,v:usize)->Option<Bits>{
        if s.known[v]{return None}
        let mut q=off(&q,&l.own[v]); if l.dead(&q){return None}
        for &d in &self.asks[v]{q=l.need(q,d,s.n[d])?;}
        if l.dead(&q){None}else{Some(q)}}
    fn add(&self,s:&State,q:Bits,v:usize)->State{let mut t=s.clone();t.q=q;t.known[v]=true;for &d in &self.asks[v]{t.n[d]=(t.n[d]+1).min(2);}t}
    fn cases(&self,l:&Lists,s:&State,d:usize)->Option<(Vec<(usize,Bits)>,Option<Bits>)>{
        if s.n[d]>=2{return None}
        let rest=if s.n[d]==0{None}else{let r=off(&s.q,&l.set[d]);if l.dead(&r){None}else{Some(r)}};
        Some((self.row[d].iter().filter_map(|&v|self.left(l,s,s.q,v).map(|q|(v,q))).collect(),rest))}
    /// The weight of each word's state (infinite: none).
    fn scan(&self,l:&Lists,set:&Setting,s:&State)->Vec<f64>{
        (0..self.row.len()).map(|v|self.left(l,s,s.q,v).map_or(0.0,|q|self.size(l,set,&q))).collect()}
    fn size(&self,l:&Lists,set:&Setting,q:&Bits)->f64{let mut x=set.base;for p in &l.part{x+=set.pow[count(&and(q,p)) as usize]}x}
    fn sums(&self,l:&Lists,set:&Setting,s:&State,mut f:impl FnMut(f64,usize)->bool){
        let w=self.scan(l,set,s);
        for d in 1..self.row.len(){ if set.full&& !self.full[d]||s.n[d]>=2||s.n[d]==1&&zero(&and(&s.q,&l.set[d])){continue}
            let mut x:f64=self.row[d].iter().map(|&v|w[v]).sum();
            if s.n[d]==1{let r=off(&s.q,&l.set[d]);if !l.dead(&r){x+=self.size(l,set,&r)}}
            if f(x,d){return}}}
    fn solve(&self,l:&Lists,set:&Setting,s:State,out:&mut Vec<usize>,limit:usize)->bool{
        if out.len()>limit{return false}
        let mut best=vec![];let mut done=0;
        self.sums(l,set,&s,|x,d|{if x==0.0{done=d;return true} best.push((x,d));false});
        if done>0{out.push(done);return true}
        best.sort_by(|a,b|a.partial_cmp(b).unwrap()); best.truncate(set.width);
        let mut top=(f64::MAX,0);
        if set.width==1 { if let Some(b)=best.first(){top=*b} } else {
        for &(_,d) in &best{let(vs,rest)=self.cases(l,&s,d).unwrap();
            let mut st:Vec<State>=vs.iter().map(|&(v,q)|self.add(&s,q,v)).collect(); if let Some(r)=rest{st.push(State{q:r,..s.clone()})}
            let mut sum=0.0;
            for t in &st{let mut low=f64::MAX;self.sums(l,set,t,|x,_|{low=low.min(x);low==0.0});sum+=set.step+low;if sum>=top.0{break}}
            if sum<top.0{top=(sum,d)}}}
        if top.1==0{return false}
        let(vs,rest)=self.cases(l,&s,top.1).unwrap(); out.push(top.1);
        for(v,q) in vs{if !self.solve(l,set,self.add(&s,q,v),out,limit){return false}}
        rest.map_or(true,|r|self.solve(l,set,State{q:r,..s},out,limit))}
    fn start(&self,l:&Lists,ws:&[usize])->Option<State>{
        let k=self.row.len();let mut q=[0;L];for p in &l.part{for i in 0..L{q[i]|=p[i]}}
        let mut s=State{n:vec![0;k],known:vec![false;k],q};
        for &v in ws{let q=self.left(l,&s,s.q,v)?;s=self.add(&s,q,v);}Some(s)}
    /// How many steps the kernel needs, if it accepts them.
    fn right(&self,l:&Lists,s:Option<State>,cs:&[usize])->Option<usize>{
        let mut stack:Vec<State>=s.into_iter().collect();
        for (i,&d) in cs.iter().enumerate(){let Some(s)=stack.pop() else{return Some(i)};let(vs,rest)=self.cases(l,&s,d)?;
            if let Some(r)=rest{stack.push(State{q:r,..s.clone()})} for &(v,q) in vs.iter().rev(){stack.push(self.add(&s,q,v))}}
        if stack.is_empty(){Some(cs.len())}else{None}}
}
struct Setting{width:usize,base:f64,pow:Vec<f64>,step:f64,full:bool}
fn main(){
    let arg=|i:usize,d:usize|std::env::args().nth(i).map_or(d,|x|x.parse().unwrap());
    let(k,most,tries,threads)=(arg(1,6),arg(2,3000),arg(3,2),arg(4,2));
    let p=Problem::new(k as u8);let mut text=String::new();std::io::stdin().read_to_string(&mut text).unwrap();
    let nums=|x:&str|x.split_whitespace().map(|x|x.parse().unwrap()).collect::<Vec<usize>>();
    let lines:Vec<(Vec<usize>,Vec<Vec<usize>>)>=text.lines().map(|l|{let mut a=l.split('|');(nums(a.next().unwrap()),a.next().unwrap().split(';').map(nums).collect())}).collect();
    let g=|width,base,power:f64,step|Setting{width,base,step,full:false,pow:(0..=64*L).map(|x|(x as f64).powf(power)).collect()};
    let mut settings=vec![g(1,3.0,0.3,0.0),g(6,3.0,0.3,0.0),g(6,20.0,1.0,10.0),g(25,3.0,0.3,0.0),g(25,3.0,1.0,0.0)];
    if k==7{settings=vec![Setting{full:true,..g(12,1.0,0.0,0.0)},Setting{full:true,..g(12,3.0,0.3,0.0)},g(1,3.0,0.3,0.0),g(6,3.0,0.3,0.0)]}
    let next=AtomicUsize::new(0);let o=Mutex::new(());
    std::thread::scope(|sc|{for _ in 0..threads{std::thread::Builder::new().stack_size(1<<30).spawn_scoped(sc,||loop{
        let i=next.fetch_add(1,Ordering::Relaxed);if i>=lines.len(){break}
        let(ws,sets)=&lines[i];let l=p.lists(sets);let mut best:Option<Vec<usize>>=None;
        let st=p.start(&l,ws);
        if st.is_none(){best=Some(vec![])}else{let s=st.unwrap();for set in settings.iter().take(tries){let limit=best.as_ref().map_or(most,|b|b.len()-1);let mut out=vec![];
            if limit>0&&p.solve(&l,set,s.clone(),&mut out,limit)&&out.len()<=limit{best=Some(out)}}}
        let r=match best{None=>format!("{i}: possible"),Some(mut cs)=>{
            let mut w=ws.clone();for v in ws.iter().rev(){let less:Vec<usize>=w.iter().copied().filter(|x|x!=v).collect();if let Some(n)=p.right(&l,p.start(&l,&less),&cs){w=less;cs.truncate(n)}}
            let j=|l:&[usize]|l.iter().map(|x|x.to_string()).collect::<Vec<_>>().join(" ");format!("{i}: {} | {}",j(&w),j(&cs))}};
        let _g=o.lock().unwrap();println!("{r}");std::io::stdout().flush().unwrap();
    }).unwrap();}});
}
