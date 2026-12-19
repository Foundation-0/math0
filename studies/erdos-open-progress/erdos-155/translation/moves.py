"""Independent search for two-part translations using partial sumsets."""
from sys import argv


def feasible(points,n,h,early=False):
    # Each point is left fixed or moved. Prune on the current diameter and
    # incremental sumset uniqueness. Handle one deletion at an arbitrary depth.
    def extend(i, placed, used, gone, lo, hi):
        if i == len(points):
            return int(gone)
        a = points[i]
        count = 0
        if not gone:
            count += extend(i+1,placed,used,True,lo,hi)
        for y in (a,a+h):
            if early and count:
                return 1
            if y in placed or y >= lo+n or y <= hi-n:
                continue
            extra = {x+y for x in placed}
            extra.add(2*y)
            if used.isdisjoint(extra):
                count += extend(i+1,placed+(y,),used|extra,gone,min(lo,y),max(hi,y))
        return count
    return extend(0,(),set(),False,4*n+20,-4*n-20)


def ends_first(r):
    return tuple(y for pair in zip(r,r[::-1]) for y in pair)[:len(r)]


def run(path):
    with open(path) as stream:
        rows = stream.read().splitlines()
    for row in rows:
        label, width, raw = row.split()
        n = int(width)
        r = tuple(map(int,raw.split(',')))
        pairs = {x+y for x in r for y in r}
        if min(r)<1 or max(r)>n+3 or 2*len(pairs)!=len(r)*(len(r)+1):
            raise ValueError(label)
        starts = ends_first(r)
        hits = [feasible(starts,n,h) for h in range(1,2*n+3)]
        print(label,n,len(r),sum(hits),hits[2])


if __name__ == '__main__':
    run(argv[1])
