"""A shortest generator word for every relative destination on the three digraphs."""
from collections import Counter
from degree import permutation, compose
from graph_core import need


def routing(doc):
    data = doc["construction"]
    n,k = doc["n"],data["alphabet"]
    ident = tuple(range(k))
    gs = [permutation(k,p) for p in data["cycles"]]
    group,words = [ident],[[]]
    index = {ident:0}
    for i,x in enumerate(group):
        for j,s in enumerate(gs):
            y = compose(x,s)
            if y not in index:
                index[y] = len(group)
                group.append(y)
                words.append(words[i]+[j])
    edges = {tuple(e) for e in doc["edges"]}
    step = [[index[compose(x,s)] for s in gs] for x in group]
    need(len(group)==n and {(u,v) for u,row in enumerate(step) for v in row}==edges,
         "routing table arc order")
    load = Counter()
    for a,x in enumerate(group):
        reached = set()
        for b,w in enumerate(words):
            u = a
            for j in w:
                v = step[u][j]
                load[u,v] += 1
                u = v
            need(group[u]==compose(x,group[b]),"relative address")
            reached.add(u)
        need(len(reached)==n,"routing coverage")
    counts = [sum(w.count(j) for w in words) for j in range(len(gs))]
    need(all(load[u,v]==counts[j] for u,row in enumerate(step) for j,v in enumerate(row)),
         "translation-invariant loads")
    return dict(words=words, per_arc_by_generator=counts,
                largest_load=max(counts),total_hops=n*sum(counts))
