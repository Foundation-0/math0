// B. Read bits by triangular indices. Search for a stable odd-cycle transversal.
use std::io::{self,BufRead};
use std::fs::read_to_string;
type Board = [u64;47];

fn read_graph(n:usize,line:&str) -> Option<Board> {
    let b=line.as_bytes();
    if !(1..=47).contains(&n) || b.len()!=1+(n*(n-1)).div_ceil(12)
        || b[0] as usize!=n+63 || b.iter().any(|&x| !(63..=126).contains(&x)) {return None;}
    let at=|t:usize| (b[1+t/6]-63) & (32>>(t%6)) !=0;
    if (n*(n-1)/2..6*(b.len()-1)).any(at){return None;}
    let mut g=[0;47];
    for v in 1..n {
        for w in 0..v {
            if at(v*(v-1)/2+w){g[v]+=1u64<<w;g[w]+=1u64<<v;}
        }
    }
    if g[..n].iter().any(|x| x.count_ones()!=g[0].count_ones()){return None;}
    Some(g)
}
fn pop(z:&mut u64)->usize {
    let v=z.trailing_zeros() as usize;
    *z &= *z-1;
    v
}
fn two(g:&Board,mut todo:u64)->bool {
    while todo!=0 {
        let mut front=todo & todo.wrapping_neg();
        while front!=0 {
            let mut nb=0;
            let mut f=front;
            while f!=0 {nb |= g[pop(&mut f)];}
            if nb&front!=0 {return false;}
            todo ^= front;
            front=nb & todo;
        }
    }
    true
}
// Only maximal stable sets need be tried. Branch over all stable extensions.
fn cover(g:&Board,rest:u64,mut candidates:u64)->bool {
    if candidates==0 {return two(g,rest);}
    while candidates!=0 {
        let i=pop(&mut candidates);
        if cover(g,rest^(1<<i),candidates & !g[i]) {return true;}
    }
    false
}
fn hard(g:&Board,mask:u64)->bool {
    if mask.count_ones()<4 {return false;}
    let mut rest=mask;
    let pivot=pop(&mut rest);
    !cover(g,rest,rest & !g[pivot])
}
fn proper(g:&Board,n:usize,p:&[u8],limit:u8)->bool{
    if p.len()!=n || p.iter().any(|&x| x<b'0' || x>=b'0'+limit) {return false;}
    for v in 1..n {
        for w in 0..v {
            if p[v]==p[w] && g[v]>>w&1==1 {return false;}
        }
    }
    true
}
fn decimal(s:&str)->Option<u64>{
    if s.len()>1 && s.starts_with('0') || !s.bytes().all(|c| c.is_ascii_digit()){return None;}
    s.parse().ok()
}
fn accept(g:&Board,n:usize,line:&str)->Option<bool>{
    if let Some(s)=line.strip_prefix('C'){return Some(proper(g,n,s.as_bytes(),6));}
    let (x,y)=line.strip_prefix('W')?.split_once(' ')?;
    let a=decimal(x)?;
    let b=decimal(y)?;
    Some(a&b==0 && (a|b)>>n==0 && (a|b)&1==0 && hard(g,a) && hard(g,b))
}
// Bron-Kerbosch with pivoting. Compute the exact clique number.
fn largest(g:&Board,mut p:u64,mut x:u64)->u32{
    if p==0 {return 0;}
    let pivot=(p|x).trailing_zeros() as usize;
    let mut choice=p & !g[pivot];
    let mut best=0;
    while choice!=0 {
        let i=pop(&mut choice);
        best=best.max(1+largest(g,p&g[i],x&g[i]));
        p ^= 1<<i;
        x |= 1<<i;
    }
    best
}
fn special(g:&Board,n:usize,s:&str)->bool{
    if n!=39 || !proper(g,n,s.as_bytes(),7){return false;}
    let all=(1<<39)-1;
    let mut h=*g;
    for (i,r) in h.iter_mut().take(39).enumerate(){*r ^= all ^ (1<<i);}
    let common=|u:usize,v:usize|(0..39).filter(|i| (g[u]>>i)&1!=0 && (g[v]>>i)&1!=0).collect::<Vec<_>>();
    largest(g,all,0)==3 && largest(&h,all,0)==6 && g[1]&1!=0 &&
    common(0,1)==vec![14] && common(0,14).len()==5 && common(1,14).len()==4
}
fn main(){
    if std::env::args().len()>1 {
        let mut cases=io::stdin().lock().lines().map(Result::unwrap);
        while let Some(order)=cases.next(){
            let row=cases.next().unwrap();
            let cert=cases.next().unwrap();
            let n=decimal(&order).unwrap_or(0) as usize;
            let good=read_graph(n,&row).is_some_and(|g| match cert.strip_prefix('E'){
                Some(s)=>special(&g,n,s),
                None=>accept(&g,n,&cert)==Some(true),
            });
            println!("{}",if good {"ACCEPT"}else{"REJECT"});
        }
        return;
    }
    let sizes=[21,25,27,33,35,39,45,47];
    let counts=[240,464,1434,6768,11150,48462,399420,364724];
    for (n,expected) in sizes.into_iter().zip(counts){
        let source=read_to_string(format!("{n}.g6")).unwrap();
        let proofs=read_to_string(format!("{n}.cert")).unwrap();
        let mut p=proofs.lines();
        let mut w=0;
        let mut k=0;
        for record in source.lines(){
            k+=1;
            let g=read_graph(n,record).expect("graph6");
            let proof=p.next().expect("missing row");
            if accept(&g,n,proof)!=Some(true){panic!("invalid row {k} of {n}");}
            if proof.starts_with('W'){w+=1;}
            if k==6919 && n==39 && !special(&g,n,"012212123365432415342003616054156403405"){panic!("example");}
        }
        if k!=expected || p.next().is_some(){panic!("length");}
        println!("{n} {k} {} {w}",k-w);
    }
    println!("39/6919 chi=7 omega=3 alpha=6 asymmetric-edge=0,1");
}
