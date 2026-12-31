"""Closed manifest of the mathematical objects to regenerate and check."""
import cages
import degree
import expanders
from graph_core import RES, load, need

FOLDERS = {"degree_diameter":{**degree.NAMES,**expanders.RECORDS},
           "cages":{**cages.RECORDS, **cages.QC},
           "expanders":expanders.CASES.keys()-expanders.RECORDS.keys()}


def check_degree(doc):
    if doc["id"] in expanders.RECORDS:
        expanders.verify_special(doc)
    else:
        degree.verify_special(doc)


CHECKS = {"degree_diameter":check_degree, "cages":cages.verify_special,
          "expanders":expanders.verify_special}
EXTRA = {"general_4_5","general_6_4","cage_k4_g10","cage_k6_g7","cage_k9_g7",
         "cage_k14_g5","cage_k4_g12","cage_k13_g6","cage_k15_g6","cage_k16_g6"}


def selected(doc,adj):
    key = doc["id"]
    return (key in expanders.CASES or key.startswith(("vt_directed_", "loz_")) or key in EXTRA
            or (not doc["directed"] and len(adj)<=275 and len(set(map(len,adj)))==1))


def check_names(folder, names):
    actual = {p.name for p in (RES/folder).iterdir()}
    expected = {key+".json" for key in names}
    need(actual==expected, f"inventory {folder}: {sorted(actual^expected)}")


def graphs():
    for folder,names in FOLDERS.items():
        check_names(folder,names)
        for name in sorted(names):
            doc = load(RES/folder/(name+".json"))
            need(doc["id"] == name, "file name mismatch")
            yield folder,doc
