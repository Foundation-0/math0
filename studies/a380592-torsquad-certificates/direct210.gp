\\ Optional supplementary discovery replay with PARI/GP 2.19.
default(nbthreads,1);
a=99344702981329;b=-1629395314605555940800000;d=2740223761;
E=ellinit([0,a,0,b,0]);T=ellinit([0,a*d,0,b*d^2,0]);
print(ellrank(T,6));
print(ellrank(E,1));
