#!/usr/bin/env python3
"""Post-order stack planner for certificate port files.

Naive verification holds every port file at once. A heavy-child-first
post-order walk holds a stack instead. The stack peak P(T) is:

  leaf label = the leaf's port-file count (or 1, for the unit pebble count)
  internal label = max over children, heaviest first, of (child label + i)

where i is the number of siblings already finished (0 for the heaviest).
Each finished sibling leaves one result slot. The child's own label is the
number of slots live inside that subtree. Evaluating the heavier child
first keeps fewer result slots on the stack during the expensive subtree.

The Strahler number is the same tree with unit leaves and the tie rule:
if two or more children share the maximum, add one, otherwise keep the maximum.

The real tree is the quadtree whose leaves are the certificate cells in
cert_leaves.json. Those leaves partition the quarter square. Port weights
are the count of count/ports/*/<level>_<i>_<j>.npz members.
"""

from __future__ import annotations

import itertools
import json
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import mech_a_oracle as oracle


def check(cond, msg):
    if not cond:
        raise SystemExit("CHECK_FAIL: " + msg)


class Node:
    def __init__(self, level, i, j, weight, leaf):
        self.level = level
        self.i = i
        self.j = j
        self.weight = weight
        self.leaf = leaf
        self.children = []


def stack_peak(node, leaf_label, order):
    """Heavy, light, or geometric child order. See the module docstring."""
    if not node.children:
        return leaf_label(node)
    scored = [(stack_peak(child, leaf_label, order), child) for child in node.children]
    if order == "heavy":
        scored.sort(key=lambda item: (-item[0], item[1].level, item[1].i, item[1].j))
    elif order == "light":
        scored.sort(key=lambda item: (item[0], item[1].level, item[1].i, item[1].j))
    elif order == "geom":
        scored.sort(key=lambda item: (item[1].i, item[1].j))
    else:
        check(False, "unknown order %s" % order)
    best = 0
    for index, (label, _child) in enumerate(scored):
        best = max(best, label + index)
    return best


def strahler(node):
    if not node.children:
        return 1
    values = sorted((strahler(child) for child in node.children), reverse=True)
    if len(values) > 1 and values[0] == values[1]:
        return values[0] + 1
    return values[0]


def port_label(node):
    return node.weight


def pebble_label(node):
    return 1


def _next_id(counter):
    value = counter[0]
    counter[0] = value + 1
    return value


def balanced_kary(k, depth, leaf_weight, counter):
    if depth == 0:
        return Node(0, _next_id(counter), 0, leaf_weight, True)
    node = Node(depth, _next_id(counter), 0, 0, False)
    node.children = [balanced_kary(k, depth - 1, leaf_weight, counter) for _ in range(k)]
    return node


def skewed_kary(k, depth, leaf_weight, counter):
    """One chain child, plus k-1 leaves at every internal node."""
    if depth == 0:
        return Node(0, _next_id(counter), 0, leaf_weight, True)
    node = Node(depth, _next_id(counter), 0, 0, False)
    node.children.append(skewed_kary(k, depth - 1, leaf_weight, counter))
    for _ in range(k - 1):
        node.children.append(Node(0, _next_id(counter), 0, leaf_weight, True))
    return node


def brute_min_peak(labels):
    best = None
    for perm in itertools.permutations(labels):
        peak = 0
        for index, label in enumerate(perm):
            peak = max(peak, label + index)
        if best is None or peak < best:
            best = peak
    heavy = sorted(labels, reverse=True)
    got = 0
    for index, label in enumerate(heavy):
        got = max(got, label + index)
    check(got == best, "heavy-first missed the minimum for %s" % (labels,))
    return got


def load_leaves(path):
    payload = json.loads(Path(path).read_text(encoding="utf-8"))
    check(payload["dataset"] == "tristanbuckmaster/navier-stokes-certificate", "dataset")
    check(payload["h0"] == oracle.H0, "h0")
    check(payload["lmax"] == oracle.LMAX, "lmax")
    check(payload["forcing_radius"] == oracle.FORCING_RADIUS, "radius")
    check(payload["n_cells"] == oracle.N_CELLS, "n_cells field")
    check(payload["n_port_files"] == oracle.NAIVE_PORT_FILES, "n_port_files field")
    leaves = []
    for row in payload["leaves"]:
        check(len(row) == 4, "leaf row")
        level, i, j, weight = row
        check(type(level) is int and type(i) is int and type(j) is int and type(weight) is int, "leaf types")
        check(0 <= level <= oracle.LMAX, "level")
        check(0 <= i < (1 << level) and 0 <= j < (1 << level), "index")
        check(weight >= 0, "weight")
        leaves.append((level, i, j, weight))
    check(len(leaves) == oracle.N_CELLS, "leaf count %s" % len(leaves))
    check(leaves == sorted(leaves), "leaves not sorted")
    check(len(set(leaves)) == len(leaves), "duplicate leaf key")
    return leaves


def build_quadtree(leaves):
    """Parents are the dyadic ancestors. Leaves are the certificate cells."""
    nodes = {}

    def get_node(level, i, j):
        key = (level, i, j)
        node = nodes.get(key)
        if node is None:
            node = Node(level, i, j, 0, False)
            nodes[key] = node
        return node

    leaf_keys = set()
    for level, i, j, weight in leaves:
        if (level, i, j) in leaf_keys:
            check(False, "duplicate leaf")
        leaf_keys.add((level, i, j))
        leaf = get_node(level, i, j)
        check(not leaf.children, "leaf is an ancestor of another cell")
        leaf.leaf = True
        leaf.weight = weight
        child = leaf
        cl, ci, cj = level, i, j
        while cl > 0:
            pl, pi, pj = cl - 1, ci // 2, cj // 2
            parent = get_node(pl, pi, pj)
            check(not parent.leaf, "a certificate cell contains a smaller cell")
            quad = (ci % 2, cj % 2)
            found = None
            for existing in parent.children:
                if (existing.i % 2, existing.j % 2) == quad and existing.level == cl:
                    found = existing
                    break
            if found is None:
                parent.children.append(child)
            else:
                check(found is child, "two cells share a quadrant")
            child = parent
            cl, ci, cj = pl, pi, pj
    check((0, 0, 0) in nodes, "missing root")
    root = nodes[(0, 0, 0)]
    check(not root.leaf, "root is a leaf")
    for node in nodes.values():
        check(len(node.children) <= 4, "more than four children")
        if node.leaf:
            check(not node.children, "leaf has children")
        else:
            check(node.children, "empty internal node")
            quads = []
            for child in node.children:
                check(child.level == node.level + 1, "child level")
                check(child.i // 2 == node.i and child.j // 2 == node.j, "child parent")
                quads.append((child.i % 2, child.j % 2))
            check(len(quads) == len(set(quads)), "repeated quadrant")
    return root, nodes


def classify_leaves(leaves):
    counts = {"interior": 0, "exterior": 0, "straddle": 0}
    ports = {"interior": 0, "exterior": 0, "straddle": 0}
    on_circle = 0
    floor_below = 0
    floor_high = 0
    exterior_ports_below = 0
    for level, i, j, weight in leaves:
        kind = oracle.cell_kind(level, i, j)
        counts[kind] += 1
        ports[kind] += weight
        if oracle.corner_on_circle(level, i, j):
            on_circle += 1
        if kind != "exterior":
            continue
        scale = 1 << level
        close = (i * oracle.H0) * (i * oracle.H0) + (j * oracle.H0) * (j * oracle.H0)
        k = oracle.minimal_transport_k(close, scale * scale)
        if k - 1 < oracle.L_STAR:
            floor_below += 1
            exterior_ports_below += weight
        else:
            floor_high += 1
    return {
        "cells": counts,
        "ports": ports,
        "on_circle": on_circle,
        "h_norm_floor_below_78": floor_below,
        "h_norm_floor_at_least_78": floor_high,
        "h_norm_exterior_ports_below_78": exterior_ports_below,
    }


def area_ok(leaves):
    total = sum((Fraction(oracle.H0, 1 << level) ** 2 for level, _i, _j, _w in leaves), Fraction(0))
    return total == Fraction(oracle.H0) ** 2


def run(leaves_path=None):
    oracle_report = oracle.self_check()
    check(oracle_report["status"] == "PASS", "oracle")

    for labels in (
        [1, 1],
        [5, 1, 1, 1],
        [0, 0, 0, 0],
        [119, 100, 9, 0],
        [4, 4, 4, 7, 2, 9],
    ):
        brute_min_peak(labels)

    balanced = balanced_kary(8, 4, 5, [0])
    skewed = skewed_kary(8, 4, 5, [0])
    check(strahler(balanced) == 5, "balanced strahler")
    check(stack_peak(balanced, pebble_label, "heavy") == 1 + 7 * 4, "balanced pebble")
    check(stack_peak(balanced, port_label, "heavy") == 5 + 7 * 4, "balanced port")
    check(
        stack_peak(balanced, port_label, "light") == stack_peak(balanced, port_label, "heavy"),
        "balanced order",
    )
    check(strahler(skewed) == 2, "skewed strahler")
    check(stack_peak(skewed, pebble_label, "heavy") == 8, "skewed pebble")
    check(stack_peak(skewed, port_label, "heavy") == 12, "skewed port heavy")
    check(stack_peak(skewed, port_label, "light") == 33, "skewed port light")

    path = Path(leaves_path) if leaves_path else Path(__file__).resolve().parent / "cert_leaves.json"
    leaves = load_leaves(path)
    check(sum(weight for _l, _i, _j, weight in leaves) == oracle.NAIVE_PORT_FILES, "port sum")
    check(area_ok(leaves), "cells do not partition the quarter square")
    root, nodes = build_quadtree(leaves)
    kinds = classify_leaves(leaves)
    check(sum(kinds["cells"].values()) == oracle.N_CELLS, "kind cells")
    check(sum(kinds["ports"].values()) == oracle.NAIVE_PORT_FILES, "kind ports")
    check(kinds["on_circle"] == 0, "a cell corner lies on |y| = 165")
    check(kinds["cells"]["interior"] == 1334, "interior cells")
    check(kinds["cells"]["exterior"] == 1182, "exterior cells")
    check(kinds["cells"]["straddle"] == 32, "straddle cells")
    check(kinds["ports"]["interior"] == 75022, "interior ports")
    check(kinds["ports"]["exterior"] == 567, "exterior ports")
    check(kinds["ports"]["straddle"] == 210, "straddle ports")
    check(kinds["h_norm_floor_below_78"] == 819, "h_norm below")
    check(kinds["h_norm_floor_at_least_78"] == 363, "h_norm high")
    check(kinds["h_norm_exterior_ports_below_78"] == 567, "h_norm exterior ports")

    max_ports = max(weight for _l, _i, _j, weight in leaves)
    port_heavy = stack_peak(root, port_label, "heavy")
    port_light = stack_peak(root, port_label, "light")
    port_geom = stack_peak(root, port_label, "geom")
    check(port_heavy >= max_ports, "peak below the heaviest cell")
    check(port_heavy <= port_light, "heavy-first lost to light-first")
    check(port_heavy <= port_geom, "heavy-first lost to geometric order")
    check(port_heavy < oracle.NAIVE_PORT_FILES, "stack did not beat full materialization")
    check(port_heavy == 125, "real port heavy %s" % port_heavy)
    check(port_light == 164, "real port light %s" % port_light)
    check(port_geom == 130, "real port geom %s" % port_geom)
    check(stack_peak(root, pebble_label, "heavy") == 12, "real pebble")
    check(strahler(root) == 6, "real strahler")
    check(len(nodes) == 3397, "nodes %s" % len(nodes))
    check(sum(1 for _l, _i, _j, weight in leaves if weight) == 867, "ported cells")
    check(max_ports == 119, "max ports %s" % max_ports)

    share = Fraction(oracle.NAIVE_PORT_FILES, oracle.DATA_FILES)
    hundredths = (oracle.NAIVE_PORT_FILES * 10000 + oracle.DATA_FILES // 2) // oracle.DATA_FILES
    check(hundredths == 9396, "percent hundredths %s" % hundredths)

    report = {
        "balanced_port_heavy": stack_peak(balanced, port_label, "heavy"),
        "balanced_port_light": stack_peak(balanced, port_label, "light"),
        "balanced_strahler": strahler(balanced),
        "data_files": oracle.DATA_FILES,
        "gap_exterior": oracle_report["gap_exterior"],
        "h_norm_exterior_cells_floor_at_least_78": kinds["h_norm_floor_at_least_78"],
        "h_norm_exterior_cells_floor_below_78": kinds["h_norm_floor_below_78"],
        "j1_cases": oracle_report["j1_cases"],
        "margin_166": oracle_report["margin_166"],
        "naive_ports": oracle.NAIVE_PORT_FILES,
        "octree_k": 8,
        "octree_depth": 4,
        "octree_leaf_weight": 5,
        "port_file_percent": "93.96",
        "port_file_share": str(share),
        "real_exterior_cells": kinds["cells"]["exterior"],
        "real_exterior_ports": kinds["ports"]["exterior"],
        "real_interior_cells": kinds["cells"]["interior"],
        "real_interior_ports": kinds["ports"]["interior"],
        "real_max_cell_ports": max_ports,
        "real_nodes": len(nodes),
        "real_on_circle": kinds["on_circle"],
        "real_pebble_heavy": stack_peak(root, pebble_label, "heavy"),
        "real_port_geom": port_geom,
        "real_port_heavy": port_heavy,
        "real_port_light": port_light,
        "real_ported_cells": sum(1 for _l, _i, _j, weight in leaves if weight),
        "real_straddle_cells": kinds["cells"]["straddle"],
        "real_straddle_ports": kinds["ports"]["straddle"],
        "real_strahler": strahler(root),
        "skewed_port_heavy": stack_peak(skewed, port_label, "heavy"),
        "skewed_port_light": stack_peak(skewed, port_label, "light"),
        "skewed_strahler": strahler(skewed),
        "status": "PASS",
    }
    return report


def main():
    report = run()
    for key in sorted(report):
        print("%s=%s" % (key, report[key]))


if __name__ == "__main__":
    main()
