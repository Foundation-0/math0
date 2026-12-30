OPENQASM 2.0;
include "qelib1.inc";
gate mix a,b,z { cx a,z; cx b,z; cx z,a; cx z,b; }
gate unmix a,b,z { cx z,b; cx z,a; cx b,z; cx a,z; }
gate neg a,b,z { tdg a; tdg b; t z; }
gate pos a,b,z { t a; t b; tdg z; }
gate low a,b,z { mix a,b,z; neg a,b,z; unmix a,b,z; }
gate mid a,b,c,d,z { mix a,b,z; mix c,d,b; tdg a; neg c,d,b; t z; unmix c,d,b; unmix a,b,z; }
gate tail a,b { cx a,b; tdg b; cx a,b; }
gate fan a,b,z { h z; low a,b,z; t a; t b; t z; tail a,b; h z; }
gate duo a,b,c,d,z { h z; mid a,b,c,d,z; mix c,d,a; pos c,d,a; t b; t z; unmix c,d,a; tail a,b; h z; }
gate tri a,b,c,d,e,f,z { h z; mix a,b,z; mix c,d,b; mix e,f,a; neg c,d,b; neg e,f,a; t z; unmix e,f,a; unmix c,d,b; unmix a,b,z; mix c,d,a; mix e,f,b; pos c,d,a; pos e,f,b; t z; unmix e,f,b; unmix c,d,a; tail a,b; h z; }
gate rel a,b,z { h z; low a,b,z; t z; h z; }
gate pair a,b,c,d,z { h z; mid a,b,c,d,z; t z; h z; }
gate back a,b,z { h z; tdg z; mix a,b,z; pos a,b,z; unmix a,b,z; h z; }
gate undo a,b,c,d,z { h z; tdg z; mix a,b,z; mix c,d,b; t a; pos c,d,b; tdg z; unmix c,d,b; unmix a,b,z; h z; }
qreg q[5];
x q[4]; cx q[2],q[0]; cx q[3],q[1]; fan q[0],q[1],q[4]; cx q[0],q[4];
cx q[1],q[4]; cx q[3],q[1]; cx q[2],q[0];
