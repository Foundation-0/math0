# Exact gate listings and digests

These links open the complete programs in wire order. Each pair was regenerated and checked in all three Python modes. T and T† are listed separately. Width includes all work wires. The lower table gives complete SHA-256 digests for the two formats. See the [reference snapshot](literature/snapshot.tsv) for digests of the original inputs.

| Circuit | QC | QASM | Wires | T | T† | Total T | CX | H |
|---|---|---|---:|---:|---:|---:|---:|---:|
| qcla_adder_10 | [QC](circuits/qcla_adder_10.qc) | [QASM](circuits/qcla_adder_10.qasm) | 36 | 40 | 39 | 79 | 232 | 20 |
| qcla_com_7 | [QC](circuits/qcla_com_7.qc) | [QASM](circuits/qcla_com_7.qasm) | 24 | 34 | 33 | 67 | 125 | 27 |
| qcla_mod_7 | [QC](other/circuits/qcla_mod_7.qc) | [QASM](other/circuits/qcla_mod_7.qasm) | 26 | 94 | 93 | 187 | 334 | 70 |
| csla_mux_3 | [QC](other/circuits/csla_mux_3.qc) | [QASM](other/circuits/csla_mux_3.qasm) | 15 | 20 | 19 | 39 | 86 | 14 |
| adder_8 | [QC](other/circuits/adder_8.qc) | [QASM](other/circuits/adder_8.qasm) | 24 | 40 | 39 | 79 | 136 | 30 |
| gf2^8_mult | [QC](field/circuits/gf2%5E8_mult.qc) | [QASM](field/circuits/gf2%5E8_mult.qasm) | 24 | 114 | 1 | 115 | 805 | 16 |
| gf2^16_mult | [QC](field/circuits/gf2%5E16_mult.qc) | [QASM](field/circuits/gf2%5E16_mult.qasm) | 48 | 267 | 0 | 267 | 3915 | 32 |
| mod_mult_55 | [QC](other/circuits/mod_mult_55.qc) | [QASM](other/circuits/mod_mult_55.qasm) | 9 | 8 | 9 | 17 | 37 | 6 |
| rc_adder_6 | [QC](other/circuits/rc_adder_6.qc) | [QASM](other/circuits/rc_adder_6.qasm) | 14 | 24 | 23 | 47 | 73 | 22 |
| hwb6 | [QC](hwb/hwb6.qc) | [QASM](hwb/hwb6.qasm) | 7 | 36 | 31 | 67 | 102 | 42 |
| ham15-low | [QC](other/circuits/ham15-low.qc) | [QASM](other/circuits/ham15-low.qasm) | 17 | 43 | 42 | 85 | 218 | 40 |
| ham15-med | [QC](other/circuits/ham15-med.qc) | [QASM](other/circuits/ham15-med.qasm) | 17 | 92 | 88 | 180 | 330 | 86 |
| ham15-high | [QC](other/circuits/ham15-high.qc) | [QASM](other/circuits/ham15-high.qasm) | 20 | 824 | 763 | 1587 | 1569 | 674 |
| A8 | [QC](algebra/circuits/A8.qc) | [QASM](algebra/circuits/A8.qasm) | 8 | 21 | 0 | 21 | 108 | 0 |
| B8 | [QC](algebra/circuits/B8.qc) | [QASM](algebra/circuits/B8.qasm) | 8 | 21 | 0 | 21 | 96 | 0 |
| C8 | [QC](algebra/circuits/C8.qc) | [QASM](algebra/circuits/C8.qasm) | 8 | 21 | 0 | 21 | 98 | 0 |
| D9 | [QC](algebra/circuits/D9.qc) | [QASM](algebra/circuits/D9.qasm) | 9 | 23 | 0 | 23 | 140 | 0 |
| E10 | [QC](algebra/circuits/E10.qc) | [QASM](algebra/circuits/E10.qasm) | 10 | 23 | 0 | 23 | 164 | 0 |
| ccz5 | [QC](algebra/circuits/ccz5.qc) | [QASM](algebra/circuits/ccz5.qasm) | 5 | 20 | 15 | 35 | 98 | 0 |
| ccz19 | [QC](algebra/circuits/ccz19.qc) | [QASM](algebra/circuits/ccz19.qasm) | 7 | 76 | 57 | 133 | 678 | 0 |
| ccz23 | [QC](algebra/circuits/ccz23.qc) | [QASM](algebra/circuits/ccz23.qasm) | 7 | 92 | 69 | 161 | 806 | 0 |
| t15 | [QC](algebra/circuits/t15.qc) | [QASM](algebra/circuits/t15.qasm) | 4 | 15 | 0 | 15 | 34 | 0 |
| t23 | [QC](algebra/circuits/t23.qc) | [QASM](algebra/circuits/t23.qasm) | 6 | 11 | 12 | 23 | 82 | 0 |

## SHA-256

| Circuit | QC | QASM |
|---|---|---|
| qcla_adder_10 | `41fe457384e4c02c552d0d6842f6a989842c1be7af1baabe52b51023734f2db0` | `f8716edc8494fdb2655a4610930ff699be2afb6a60984a73f4a33b9013f8d4e4` |
| qcla_com_7 | `d5365bb057509e92c62521f284cb500765e02a0fcfcea9d02396d3195479d015` | `c6975c0df01a176ce6ff49516e90a7d9b666f39aa9f776efaeab7673e80719fe` |
| qcla_mod_7 | `f60e952b95824a8391cad6337098cfb426037c8588c9338865149fabe8b07e0c` | `f5a5a4f4c5148ca44c605d353e1a603686e114adb5f6f4d5d04372f1e326d106` |
| csla_mux_3 | `16ac06ad3d85705ddfa04f5e210ec3c6046730ff7e2a76292088a619d8067655` | `e4cfc08deaac5516836955ddc3b44f3b145e91c28c7e049565de88eb1c02c029` |
| adder_8 | `ff98050bc179a1eacae02b3bc44db1d228725c77e325da63f7266bfdae4c0b61` | `584b1a3ffbb8e320eae519bd6131f149858a8c5adff350ecde2f90d9dcc6e1e7` |
| gf2^8_mult | `232503e4ce1e36750125e4c11a6c99d2d74f07d38a893365831053232c070c4f` | `8914a12adf5f7bccac8dfa7b097b0fe8035601916a554c1562b8f5b9eb53377f` |
| gf2^16_mult | `76d0cacfa76a3d8431a5d214521f9a007ad013ade129b257b8bd4a3174061f6e` | `0d37815a6203cd3e1da1ea90ae79e93adabde6704c032bdb21b240f3cb52a44e` |
| mod_mult_55 | `82688e686b545fbf3664d07cab9a1b2a7c5f68a470e86819ec50bdf0efda3437` | `9e13d09e13a7242603989c8b64dd4f0e6da5120ea06409fc8f3b8f35de4e919b` |
| rc_adder_6 | `a041b1353ccc031ef7c752da594a1279ed90f1463bac46e53d752e48d3a3857f` | `087c9be1f91680d2eaf65de75c9656e21920c9163c79c3b4f51fa87071de90f7` |
| hwb6 | `f50c209ab6343003e8119355ffacdfba4ea78066cedb200fbb95359b8f1c08db` | `480274c2e07966ef0db2c7cedb92d730d0dd4eae935c380d17647f9d2ebb669c` |
| ham15-low | `501924cfe59f4dbd8ed95fff5c9e4204ead99a3972ea5ed1234a553b0ef4bea2` | `040acd87102bbefc1a96804caef5c1921f2cfc6f2474cae2fc1b9ca4f821851d` |
| ham15-med | `dda2cf509d7539312bc7f2f6d7c37de89c4a18210dec3699e52b6d418aa41167` | `ff47cfaa1bb4372863610de6c36d49ed73a77182361897555fd58c65a790bebe` |
| ham15-high | `3f6444ad872efade9b5093779f2fe97eb187f80b50b7bb02a47dd0e4b6f5b9e4` | `303f3d71a192908ca271db4263433abc2499ac98dfb443c59aa6604c6f779bdf` |
| A8 | `ef8d31d14877fc0233dff66eb55f46fbf05c31146e87896088c47680f364602d` | `dcde729e96627f96018b804f7622c665f21c686effc34f619ae6861af081bc0e` |
| B8 | `1a9f216578d4e41109dd70edd91fda155a3f23a0ca7e0aa7897e6a2df051d13b` | `cc94daa31b760699577a72ed079a3bba1334a60fe8af1d10c7aad0a4f1d74485` |
| C8 | `98a408827c1caa64434fa91ccd7d4ff6df24feb3f6cea4e93171cedc7f748502` | `b11c0daabadf63c316416913416848f5943d6a71819ee2736cbc48f4dc957842` |
| D9 | `3e7987afa2f0d93c2b262fa4727e2549755548cfecddb75b6f1d8d060017b6d1` | `15a9548f82f64bc902e9d642fc5ce4b6997b1fa8f04b893c5a6c70554ca1cb87` |
| E10 | `a2b1140bf6ec466ed4bbf482aa0c1d6c286b7117b05c3006db556b2910946e6b` | `61d4fe832bc34741f92aa346c0a41acf1cf0fa84cdd3a2caadf7952aa880982e` |
| ccz5 | `fae1afe57c56b0a8b039b3d30cea9198e3d1dec5a6539eea534c6044383baf86` | `db68eab7d6adefe084c89320fbdf9fda92ced2a8524008b33c1cb411074ef6b8` |
| ccz19 | `017e22f2cc3ed35d2788321e3a4b7dc5c7e38aba482763cd5f6d823d165e7195` | `aa465366ad65e3e8b7675c908bb57ff1870342d1ca4d6935713a0cea7d740007` |
| ccz23 | `c3366840e0ff38a2d9949163b4eef778dd51d05c55dace5b599c3b17200889c7` | `96d9906cb54fde514e3605f958a82ef299eba7c333014a9331d5e1b07f9681d0` |
| t15 | `e7ae55f696a92288b079c41e1116836a3b88efdfc1ee1e7a76a901f757024862` | `697e3d75fde0bd4c90dc6be105fd68456f9abab19c960b606fbe4d1661928a42` |
| t23 | `9f21204d7e9f8a4cafb46dcc7a1e3eabd6b0cb04e7d59272a1bcd066a82035c2` | `22fd2a63427870905b01b316424f76703bc0880f7d4455c3fa320c188501b9ba` |
