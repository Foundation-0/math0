\\ Optional discovery replay. The Python verifier needs no PARI installation.
default(nbthreads,1);
a=-11000619296783;b=152921368261022691283439616;d=-183443183;
E=ellinit([0,a,0,b,0]);T=ellinit([0,a*d,0,b*d^2,0]);
print("E ");print(ellrank(E,3));
print("T ");print(ellrank(T,3));
