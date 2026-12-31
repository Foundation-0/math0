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
qreg q[24];
h q[19];
x q[0]; x q[3]; x q[6]; x q[10]; x q[13];
x q[17]; x q[21]; cx q[0],q[1]; cx q[0],q[2]; rel q[0],q[1],q[2];
cx q[3],q[4]; cx q[3],q[5]; cx q[2],q[3]; rel q[3],q[4],q[5]; cx q[2],q[3];
cx q[6],q[7]; cx q[6],q[9]; cx q[5],q[6]; rel q[6],q[7],q[9]; cx q[5],q[6];
cx q[10],q[11]; cx q[10],q[12]; cx q[9],q[10]; pair q[10],q[11],q[5],q[8],q[12]; cx q[9],q[10];
cx q[13],q[14]; cx q[13],q[16]; cx q[12],q[13]; rel q[13],q[14],q[16]; cx q[12],q[13];
cx q[17],q[18]; cx q[17],q[20]; cx q[16],q[17]; pair q[17],q[18],q[12],q[15],q[20]; cx q[16],q[17];
cx q[21],q[22]; cx q[21],q[23]; cx q[20],q[21]; duo q[21],q[22],q[12],q[19],q[23]; cx q[20],q[21];
cx q[21],q[22]; cx q[16],q[17]; undo q[17],q[18],q[12],q[15],q[20]; cx q[16],q[17]; cx q[17],q[20];
cx q[17],q[18]; cx q[12],q[13]; back q[13],q[14],q[16]; cx q[12],q[13]; cx q[13],q[16];
cx q[13],q[14]; cx q[9],q[10]; undo q[10],q[11],q[5],q[8],q[12]; cx q[9],q[10]; cx q[10],q[12];
cx q[10],q[11]; cx q[5],q[6]; back q[6],q[7],q[9]; cx q[5],q[6]; cx q[6],q[9];
cx q[6],q[7]; cx q[2],q[3]; back q[3],q[4],q[5]; cx q[2],q[3]; cx q[3],q[5];
cx q[3],q[4]; back q[0],q[1],q[2]; cx q[0],q[2]; cx q[0],q[1]; x q[0];
x q[3]; x q[6]; x q[10]; x q[13]; x q[17];
x q[21]; x q[23];
