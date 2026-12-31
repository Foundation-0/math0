default(nbthreads,1)
D=2740223761;
P=hyperellratpoints(D*(2*x-1)*(4*x^2-2*x-1),100000);
print(P);
t=210/187;r=-t*t/(t*t-3*t+1);a=1+t-r*t;b=r*t*(1-r);
E=ellinit([a,b,b,0,0]);F=ellminimalmodel(E,&v);
print("F ",F[1..5]," ",v)
G=ellminimalmodel(elltwist(F,4*D),&w);
print("G ",G[1..5]," ",w)
print(ellrank(F,2))
print(ellrank(G,2))
print(gettime())
