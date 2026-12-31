# Reproduction interfaces


* In catalytic_sqrt_space.py p=Plan(b,d,chunk=1,base=2) uses m=p.words=ceil(b/chunk), D=d*((m-1)*(2**chunk-1)+2**(b-(m-1)*chunk)-1), N=D+1. Binary or base=2**w uses k=ceil_log2(D+2), p.size=base**k, polynomial coefficients little-endian in radix base.

  Odd prime base >=D+2 uses degree one. evaluate(nodes,root,p,tape,audit=None) returns int. nodes[id]=(children_tuple,fn) where fn(xs_tuple) returns a b-bit unsigned integer, even for leaves. Mutable tape is a flat list of d*m integers in [0,p.size).

  The output starts at zero. audit(id,depth,target,before,after) on EVERY return, depth root 0, target block index 0..d, before and after flat tuples incl output, root target d. Only slice [target*m:(target+1)*m] may change. calls(nodes,root,p) counts invocations incl root, C=1+2*N*sum(child C).

* L(x)=(x-1).bit_length(). space(b,d,h,chunk=1) is (d+1)*m*k + d*b + h*L(2*d*N) + L(h+1) + L((2*d+1)*N+2) total bits binary plan, h max edges. Terms are registers, grid counter, sample/child/direction frames including implicit path, depth, current PC incl exit and halt.

  ROM and combinational logic are stateless.

  block_space(t,k,chunk=1) is B+space(2*k+1,2,B-1,chunk), B=ceil(t/k) padded block budget.

  optimum(t) returns min (bits,k,chunk) over 1<=k<=t, 1<=chunk<=2*k+1.

  crossover() returns first t with optimum(t)[0] < t.

* In williams_blocks.py direct(x,k,B) and solve(x,k,B,core=None,tape=None,audit=None) return (code,root).

  trial(x,k,B,code,core=None,tape=None,audit=None) returns root. Supply catalytic_sqrt_space module as core for catalytic run with Plan(2*k+1,2). x unsigned LSB first binary tape 0, tape 1 blank, two-sided, both start cell 0 walking +1, q=0.

  For B blocks read k cells each in current directions. Each step read a,b, write a^q^1, a^b, update q=a^b^q. On last step of block move tape 0 onward iff q=1, tape 1 onward iff q=0, else stay and reverse that tape direction. code packs block-final q LSB first. root = updated_last_block_0 | (updated_last_block_1 << k), each in increasing cell order, or 1<<(2*k) for wrong code.

* In catalytic_graph_inference.py events are (op,u,a,v), op in ('put','drop','clear','skip'), vertices 0..n-1, missing n, a in 0..r-1, v valid even if ignored.

  direct(n,r,events,start,path) returns endpoint.

  compile_graph(n,r,events,start,path) returns (nodes,root,b,d,h).

  infer(n,r,events,start,path,tape,audit=None) returns endpoint using default Plan(b,d).

  cliff(h,w) returns (clean,dirty) tuples length h+1 modulo 2**w. clean=(0,)*h+(1,), dirty[i]-clean[i]=(-1)**(h-i+1)*2**(h-i) modulo 2**w.

  pebble(nodes,root) returns tuple of (peak_slots,min_gate_evals) nondominated with atomic full output, free erasure, no sliding.

* evaluate_raw has the same interface as evaluate, but permits every binary pattern at the cell width even for odd primes. Its audit observes canonical residues.

  scalar_evaluate(nodes,root,b,d,modulus,tape,audit=None) runs a separate division-free construction on d*b unextended modular cells.

  costs(nodes,root,p) returns (calls,gate evaluations). Block trial and solve also accept a keyword argument chunk.

* Plan(b,d,base=base,limbs=m) uses a balanced partition into m symbols.

  balanced_space(b,d,h,m) evaluates the binary cost.

  balanced_optimum(t) returns (bits,k,m). For a negative control only, evaluate(...,truncate_once=True) clears the lowest bit of the first root child's first symbol on its first return. Use only with the specified witness.
