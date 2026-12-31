"""Reference implementation of the Bronze Dial scheduling rules (exact integer and rational arithmetic).

M1 schedule compiler   M2 max-plus verifier   M3 prefetch sizer   M4 trace codec + telemetry   M5 credit arbiter + bank guard

Machine: N tiles are copied through B one-tile buffers. A read issued at t delivers at t+a; a write issued at t frees its
buffer at t+b. Ports are pipelined: a cap limits how many transfers may be ISSUED in one cycle.
The checks write nothing. An adjacent dial_register.txt enables four additional codec checks.
"""
import itertools, math, re, struct, sys, zlib
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction as Fr
from pathlib import Path

FREE = 1 << 30                                              # "no limit" port count
READ, WRITE = 0, 1


class SpecError(ValueError):
    """An input is outside the model. Explicit checks keep every guard active under optimization."""


def need(ok, msg):
    if not ok:
        raise SpecError(msg)


def cdiv(a, b):
    return -(-a // b)


# ====================================================================== M1  schedule compiler
@dataclass(frozen=True)
class Machine:
    n: int
    buffers: int
    read_lat: int = 1
    write_lat: int = 1
    read_ports: int = FREE
    write_ports: int = FREE
    shared_ports: int = FREE

    def __post_init__(self):
        for k, v in self.__dict__.items():
            need(isinstance(v, int) and not isinstance(v, bool) and v >= 1, f"{k} must be an int >= 1, got {v!r}")


@dataclass(frozen=True)
class Plan:
    action: str          # KEEP_ORDER | BATCH | RETIME: the simplest order that reaches the best time found
    order: tuple         # (tile, dir) issue order, for plain in-order hardware
    cycles: int
    bound: int           # no schedule on this machine is faster
    optimal: bool        # cycles == bound; False means "not proven", not "suboptimal"
    hold: int            # H = sum of cycles tiles sit finished in a buffer
    limit: str           # BUFFER | PORT: which resource sets the bound


def critical_buffers(a, b):
    """B_c = 1 + b/a: buffers beyond this never help the SIMPLE order (free ports)."""
    return 1 + Fr(b, a)


def saturating_buffers(m):
    """Little's law: rate x hold time. More buffers never help ANY order (no shared-port cap)."""
    return min(m.read_ports, m.write_ports, m.n) * (m.read_lat + m.write_lat)


def t_first(n, B, a, b):
    """Simple order (read i, write i), free ports."""
    return max(n * a + b, cdiv(n, B) * (a + b) + ((n - 1) % B) * a)


def t_batched(n, B, a, b):
    """Batches of B reads then B writes, free ports. Optimal over all orders. a=b=1 gives T*_min = 2 ceil(N/B)."""
    return cdiv(n, B) * (a + b)


def x_retime(m, B, hold, P):
    """X_m = max_j [ j*hold + floor((m-jB)/P) ]: earliest start of read m. O(min(P, m/B))."""
    J = m // B
    # Stepping j by P changes the value by exactly P*hold - B, so each residue class of j peaks at one end of the range.
    js = set(range(min(J, P) + 1)) | set(range(max(0, J - P), J + 1)) if P < J else range(J + 1)
    return max(j * hold + (m - j * B) // P for j in js)


def t_retimed(n, B, a, b, P):
    return x_retime(n - 1, B, a + b, P) + a + b


def lower_bound(m):
    hold = m.read_lat + m.write_lat
    x = lambda P: x_retime(m.n - 1, m.buffers, hold, P) + hold
    return max(x(min(m.read_ports, m.shared_ports)), x(min(m.write_ports, m.shared_ports)),
               cdiv(2 * m.n, m.shared_ports) - 1 + m.write_lat)


def grouped_order(n, U):
    """Unroll by U and jam: U=1 is the simple order, U=B the fully batched one."""
    return tuple((i, d) for g in range(0, n, U) for d in (READ, WRITE) for i in range(g, min(n, g + U)))


def _fits(used, t, d, m):
    c = (m.read_ports, m.write_ports)[d]
    return used.get((t, d), 0) < c and used.get((t, READ), 0) + used.get((t, WRITE), 0) < m.shared_ports


def run_in_order(m, order, read_lats=None):
    """Issue strictly in program order, each transfer as early as possible. Returns (cycles, reads, writes)."""
    free, r, w, used, head, end = [0] * m.buffers, {}, {}, {}, 0, 0
    for i, d in order:
        t = max(head, free[i % m.buffers] if d == READ else r[i] + (read_lats[i] if read_lats else m.read_lat))
        while not _fits(used, t, d, m):
            t += 1
        used[t, d] = used.get((t, d), 0) + 1
        head = t
        if d == READ:
            r[i] = t
        else:
            w[i] = t
            free[i % m.buffers] = t + m.write_lat
            end = max(end, t + m.write_lat)
    return end, tuple(r[i] for i in range(m.n)), tuple(w[i] for i in range(m.n))


def run_split_queues(m, read_lats=None):
    """Independent read and write queues, each in tile order; a write goes out as soon as its data is there."""
    r, w, t = [], [], 0
    while len(w) < m.n:
        x = y = 0
        while len(w) < len(r) and y < m.write_ports and x + y < m.shared_ports \
                and r[len(w)] + (read_lats[len(w)] if read_lats else m.read_lat) <= t:
            w.append(t); y += 1
        while len(r) < m.n and x < m.read_ports and x + y < m.shared_ports \
                and (len(r) < m.buffers or (len(r) - m.buffers < len(w) and w[len(r) - m.buffers] + m.write_lat <= t)):
            r.append(t); x += 1
        t += 1
    return w[-1] + m.write_lat, tuple(r), tuple(w)


def linearize(r, w):
    """Any legal schedule, sorted by issue time (writes first on ties), is an in-order program that is at least as fast."""
    ev = [(t, 0, i, WRITE) for i, t in enumerate(w)] + [(t, 1, i, READ) for i, t in enumerate(r)]
    return tuple((i, d) for _, _, i, d in sorted(ev))


def hold_cycles(m, r, w):
    return sum(y - x - m.read_lat for x, y in zip(r, w))


def synthesize(m):
    """Evaluate every candidate order, keep the fastest; break ties by H, then by simplicity. No threshold rule is trusted."""
    _, r, w = run_split_queues(m)
    cand = [("KEEP_ORDER", grouped_order(m.n, 1))]
    cand += [("BATCH", grouped_order(m.n, U)) for U in range(2, min(m.buffers, m.n) + 1)]
    cand.append(("RETIME", linearize(r, w)))
    best = None
    for rank, (act, order) in enumerate(cand):
        T, r, w = run_in_order(m, order)
        key = (T, hold_cycles(m, r, w), rank)
        if best is None or key < best[0]:
            best = (key, act, order)
    lb = lower_bound(m)
    port = max(cdiv(m.n, min(m.read_ports, m.write_ports, m.shared_ports)) - 1 + m.read_lat + m.write_lat,
               cdiv(2 * m.n, m.shared_ports) - 1 + m.write_lat)
    return Plan(best[1], best[2], best[0][0], lb, best[0][0] == lb, best[0][1], "PORT" if port == lb else "BUFFER")


def port_saturation_guard(m):
    """Largest useful batch: P issues/cycle x latency. Beyond it a batch only makes tiles wait."""
    P = min(m.read_ports, m.write_ports, m.shared_ports)
    cap = min(m.buffers, P * max(m.read_lat, m.write_lat))
    return cap, m.buffers > cap


def pareto_front(rows, key):
    ks = [key(r) for r in rows]
    return [r for r, k in zip(rows, ks) if not any(q != k and all(x <= y for x, y in zip(q, k)) for q in ks)]


def min_barriers(deps):
    """Fewest barriers so that each dependency (u, v), u < v in program order, has one at a gap in [u, v-1]. Exact."""
    out = []
    for u, v in sorted(deps, key=lambda z: z[1]):
        need(u < v, "a dependency must point forward in program order")
        if not out or out[-1] < u:
            out.append(v - 1)
    return out


def min_barriers_cyclic(n, arcs):
    """Loop version: arcs (start, length) on n gaps in a ring. Returns (count, linear). linear=False: LP may be fractional."""
    for s, l in arcs:
        need(0 <= s < n and 1 <= l <= n, "arc outside the ring")
    if not arcs:
        return 0, True
    covered = {(s + i) % n for s, l in arcs for i in range(l - 1)}     # cut AFTER gap g is safe if no arc spans g,g+1
    linear = len(covered) < n
    s0, l0 = min(arcs, key=lambda z: z[1])
    best = n
    for p in ((s0 + i) % n for i in range(l0)):                         # some gap of the shortest arc must be used
        rest = [((s - p) % n, (s - p) % n + l) for s, l in arcs if (p - s) % n >= l]
        best = min(best, 1 + len(min_barriers(rest)))
    return best, linear


def det(M):
    M = [[Fr(x) for x in r] for r in M]
    d = Fr(1)
    for c in range(len(M)):
        p = next((r for r in range(c, len(M)) if M[r][c]), None)
        if p is None:
            return Fr(0)
        if p != c:
            M[c], M[p] = M[p], M[c]; d = -d
        d *= M[c][c]
        for r in range(c + 1, len(M)):
            f = M[r][c] / M[c][c]
            M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return d


def totally_unimodular(M):
    return all(abs(det([[M[i][j] for j in cs] for i in rs])) <= 1 for k in range(1, min(len(M), len(M[0])) + 1)
               for rs in itertools.combinations(range(len(M)), k) for cs in itertools.combinations(range(len(M[0])), k))


# ====================================================================== M2  max-plus verifier
def maxplus(a, b, B, in_order=True):
    """Read and write stations are serial. I_i = max(I_{i-1}+a_{i-1}, O_{i-B}+b_{i-B}, O_{i-1}); O_i = max(I_i+a_i, O_{i-1}+b_{i-1})."""
    need(len(a) == len(b) >= 1 and B >= 1, "profiles must match and B >= 1")
    I, O = [], []
    for i in range(len(a)):
        c = [0]
        if i:
            c.append(I[-1] + a[i - 1])
            if in_order:
                c.append(O[-1])
        if i >= B:
            c.append(O[i - B] + b[i - B])
        I.append(max(c))
        O.append(max([I[-1] + a[i]] + ([O[-1] + b[i - 1]] if i else [])))
    return I, O, O[-1] + b[-1]


def longest_path(a, b, B, in_order=True):
    """The same system as an explicit edge list solved by relaxation to a fixed point: shares no code with maxplus()."""
    n = len(a)
    E = [(("I", i), ("O", i), a[i]) for i in range(n)]
    E += [(("I", i), ("I", i + 1), a[i]) for i in range(n - 1)] + [(("O", i), ("O", i + 1), b[i]) for i in range(n - 1)]
    E += [(("O", i), ("I", i + B), b[i]) for i in range(n - B)] + ([(("O", i), ("I", i + 1), 0) for i in range(n - 1)] if in_order else [])
    t = {(s, i): 0 for s in "IO" for i in range(n)}
    changed = True
    while changed:
        changed = False
        for u, v, w in E:
            if t[u] + w > t[v]:
                t[v] = t[u] + w; changed = True
    return [t["I", i] for i in range(n)], [t["O", i] for i in range(n)], t["O", n - 1] + b[-1]


def violations(m, r, w):
    """Constraint check of a finished schedule. An empty list is a proof of legality in this model."""
    if len(r) != m.n or len(w) != m.n:
        return ["LENGTH"]
    v = [f"NEGATIVE {i}" for i in range(m.n) if r[i] < 0]
    v += [f"DATA {i}" for i in range(m.n) if w[i] < r[i] + m.read_lat]
    v += [f"BUFFER {i}->{i + m.buffers}" for i in range(m.n - m.buffers) if r[i + m.buffers] < w[i] + m.write_lat]
    R, W = Counter(r), Counter(w)
    v += [f"PORT @{t}" for t in sorted(set(R) | set(W)) if R[t] > m.read_ports or W[t] > m.write_ports or R[t] + W[t] > m.shared_ports]
    return v


def replay_ok(m, r, w):
    """Independent cycle-by-cycle replay with real buffer ownership; cross-checks violations()."""
    if min(r) < 0 or min(w) < 0:
        return False
    own = {}
    for t in range(max(max(r), max(w)) + m.write_lat + 1):
        for i in range(m.n):
            if w[i] + m.write_lat == t and own.get(i % m.buffers) == i:
                del own[i % m.buffers]
        x = y = 0
        for i in range(m.n):
            if r[i] == t:
                if i % m.buffers in own:
                    return False
                own[i % m.buffers] = i; x += 1
        for i in range(m.n):
            if w[i] == t:
                if own.get(i % m.buffers) != i or t - r[i] < m.read_lat:
                    return False
                y += 1
        if x > m.read_ports or y > m.write_ports or x + y > m.shared_ports:
            return False
    return True


def stall_tree(n, B, U, L=1, P=FREE):
    """Every Ask/Wait history. Returns (states, blocked Ask, blocked Wait, bubbles J). LAW: blkAsk - blkWait = J."""
    w = [(i, d, i % B) for i, d in grouped_order(n, U)]
    todo, states, blk_ask, blk_wait, J = [(0, 0, (), 0, 0, 0)], 0, 0, 0, 0
    while todo:
        k, t, busy, nr, nw, nb = todo.pop()
        if k == len(w) and nb == 0:
            continue
        states += 1
        ask = k < len(w) and all(not (x == w[k][2] and u > t) for x, u in busy) and (nr, nw)[w[k][1]] < P
        wait = nb > 0 or not ask
        blk_ask += not ask; blk_wait += not wait; J += nb == 0 and wait
        if ask:
            d = w[k][1]
            todo.append((k + 1, t, tuple(z for z in busy if z[1] > t) + ((w[k][2], t + L),), nr + (d == READ), nw + (d == WRITE), nb + 1))
        if wait:
            todo.append((k, t + 1, busy, 0, 0, 0))
    return states, blk_ask, blk_wait, J


def stall_run(order, B, L, P, choose):
    """One run; choose(ask_legal, wait_legal) returns True to Ask. Returns (blocked Ask, blocked Wait, early waits, bubbles)."""
    k = t = nb = blk_ask = blk_wait = early = bubbles = 0
    ready, n = [0] * B, [0, 0]
    while k < len(order) or nb:
        i, d = order[k] if k < len(order) else (0, READ)
        ask = k < len(order) and ready[i % B] <= t and n[d] < P
        wait = nb > 0 or not ask
        blk_ask += not ask; blk_wait += not wait
        if ask and (not wait or choose()):
            ready[i % B] = t + L; n[d] += 1; nb += 1; k += 1
        else:
            early += ask; bubbles += nb == 0
            t += 1; nb = 0; n = [0, 0]
    return blk_ask, blk_wait, early, bubbles


# ====================================================================== M3  prefetch sizer
def buffers_for_stride(L, R):
    """Consumer takes one tile every R cycles, reads take L: B >= ceil((L+1)/R)."""
    need(L >= 1 and R >= 1, "L and R must be >= 1")
    return cdiv(L + 1, R)


def release_margin(rel, B, L):
    """min_i (b_{i+B} - b_i - L - 1); None if no buffer is reused. >= 0 is NECESSARY for zero stalls, not sufficient."""
    return min((rel[i + B] - rel[i] - L - 1 for i in range(len(rel) - B)), default=None)


def prefetch(rel, B, L, P=FREE):
    """Earliest-issue plan. rel[i] = cycle the consumer takes tile i (non-decreasing). Returns (issue times, None) or (None, reason)."""
    need(len(rel) > 0 and B >= 1 and L >= 1 and P >= 1, "empty stream or non-positive resource")
    need(all(x <= y for x, y in zip(rel, rel[1:])), "release times must be non-decreasing")
    s = []
    for i, d in enumerate(rel):
        c = [(0, "STARTUP")]
        if i >= P:
            c.append((s[i - P] + 1, "PORT"))
        if i >= B:
            c.append((rel[i - B] + 1, "BUFFER"))
        if s:
            c.append((s[-1], "ORDER"))
        t, why = max(c, key=lambda z: z[0])
        if t + L > d:
            return None, f"{why} at tile {i}: ready {t + L}, needed {d}"
        s.append(t)
    return s, None


def prefetch_backward_ok(rel, B, L, P=FREE):
    """Same question from the deadlines backwards: latest issue times must respect the releases. Independent cross-check."""
    n, late = len(rel), [0] * len(rel)
    for i in reversed(range(n)):
        late[i] = min([rel[i] - L] + ([late[i + P] - 1] if i + P < n else []) + ([late[i + 1]] if i + 1 < n else []))
        if late[i] < (rel[i - B] + 1 if i >= B else 0):
            return False
    return True


def size_prefetch(rel, L, P=FREE):
    """Least B with zero stalls (feasibility is monotone in B). None if even B = N stalls: then ports or start-up are at fault."""
    if prefetch(rel, len(rel), L, P)[0] is None:
        return None
    lo, hi = 1, len(rel)
    while lo < hi:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if prefetch(rel, mid, L, P)[0] is not None else (mid + 1, hi)
    return lo


# ====================================================================== M4  trace codec and telemetry
CH = 20
HEAD = struct.Struct("<2sBBI")                              # magic, mode (0 raw, 1 masked), channels, rows; CRC32 follows the body


def codec_payload(rows):
    """One 20-bit channel mask per row, bit-packed LSB first, then the non-zero cells in row order."""
    acc, bits, cells = 0, 0, bytearray()
    for r in rows:
        for c, x in enumerate(r):
            if x:
                acc |= 1 << (bits + c); cells.append(x)
        bits += CH
    return acc.to_bytes(cdiv(bits, 8), "little") + bytes(cells)


def encode(rows):
    need(all(len(r) == CH and all(isinstance(x, int) and 0 <= x < 256 for x in r) for r in rows), "rows must be 20 byte-sized cells")
    masked, raw = codec_payload(rows), bytes(x for r in rows for x in r)
    mode, body = (1, masked) if len(masked) < len(raw) else (0, raw)   # dense traces fall back to raw: at most 12 bytes of growth
    blob = HEAD.pack(b"BD", mode, CH, len(rows)) + body
    return blob + struct.pack("<I", zlib.crc32(blob))


def decode(blob):
    need(len(blob) >= HEAD.size + 4, "truncated header")
    need(zlib.crc32(blob[:-4]) == struct.unpack("<I", blob[-4:])[0], "CRC mismatch")
    magic, mode, ch, n = HEAD.unpack_from(blob)
    need(magic == b"BD" and mode in (0, 1) and ch == CH, "unknown format")
    body = blob[HEAD.size:-4]
    if mode == 0:
        need(len(body) == n * CH, "raw length mismatch")
        return [list(body[i * CH:(i + 1) * CH]) for i in range(n)]
    k = cdiv(n * CH, 8)
    need(len(body) >= k, "mask plane truncated")
    masks, cells = int.from_bytes(body[:k], "little"), body[k:]
    need(masks >> (n * CH) == 0 and masks.bit_count() == len(cells) and 0 not in cells, "non-canonical body")
    it = iter(cells)
    return [[next(it) if masks >> (i * CH + c) & 1 else 0 for c in range(CH)] for i in range(n)]


def moments(c):
    """(T, W1, W2) = integrals of 1, rho, rho^2 for load word c; rho falls linearly within each beat."""
    rho = backlog(c)
    z = list(zip(rho, rho[1:]))
    return len(c), sum(Fr(x + y, 2) for x, y in z), sum(Fr(x * x + x * y + y * y, 3) for x, y in z)


def backlog(c):
    return [sum(c)] + [sum(c) - s for s in itertools.accumulate(c)]


def area_over_pi(c):
    """Dial area / pi with radius r = 1 + 5 rho/N: 8A/pi = int r^2 dt = T + (10/N) W1 + (25/N^2) W2. For N=8: 5/4 and 25/64."""
    n = sum(c)
    T, W1, W2 = moments(c)
    return (T + Fr(10, n) * W1 + Fr(25, n * n) * W2) / 8


def box(x):
    return min(x), x.index(min(x)), max(x), x.index(max(x))


def enclosure(c):
    """Fixed-size summary: moments plus box + extremum positions of the loads and of the interior backlog."""
    return moments(c), box(list(c)), box(backlog(c)[1:-1] or [0])


def same_trace(c, d):
    """An enclosure can prove two traces DIFFERENT. It can never prove them equal."""
    return "DIFFERENT" if enclosure(c) != enclosure(d) else "UNKNOWN"


def compositions(n, cap):
    if n == 0:
        yield ()
    for d in range(1, min(n, cap) + 1):
        for r in compositions(n - d, cap):
            yield (d,) + r


# ====================================================================== M5  credit arbiter and bank guard
class CreditArbiter:
    """p:q service by the balanced (Sturmian) word. One add and one compare per slot; work-conserving; credit moves only under contention."""

    def __init__(self, p, q):
        need(p >= 1 and q >= 1, "shares must be >= 1")
        g = math.gcd(p, q)
        self.p, self.q, self.m, self.acc = p // g, q // g, (p + q) // g, 0

    def grant(self, req_a=True, req_b=True):
        if not (req_a and req_b):
            return "A" if req_a else "B" if req_b else None
        self.acc += self.p
        if self.acc >= self.m:
            self.acc -= self.m
            return "A"
        return "B"


def service_error(word, p, m):
    """Range of cumulative (service - fair share), as an exact fraction of a slot."""
    s, q = 0, []
    for x in word:
        s += m * x - p; q.append(s)
    return Fr(max(q) - min(q), m)


def golden_bank(k, M):
    f = lambda z: (math.isqrt(5 * z * z) - z) // 2
    return f(k * M) - M * f(k)                              # floor(M * frac(k/phi)), exact


def xor_bank(k, M):
    g = M.bit_length() - 1
    return (k ^ k >> g ^ k >> 2 * g) % M


BANK_MAPS = {"low_bits": lambda k, M: k % M, "xor_fold": xor_bank, "golden": golden_bank}


def bank_stalls(name, stride, M, n=1024):
    """Stall cycles for n accesses, one per cycle, each bank busy M cycles."""
    free, t, f = {}, 0, BANK_MAPS[name]
    for k in range(n):
        x = f(stride * k, M)
        t = max(t, free.get(x, 0)); free[x] = t + M; t += 1
    return t - n


def bank_guard(strides, M, names=("low_bits", "xor_fold")):
    """Pick a bank map by MEASURING the declared strides: (worst stride, mean). golden is refused unless named explicitly."""
    need(M >= 2 and M & (M - 1) == 0 and strides, "M must be a power of two and strides non-empty")
    score = {}
    for nm in names:
        v = [bank_stalls(nm, s, M) for s in strides]
        score[nm] = (Fr(max(v), 1024), Fr(sum(v), 1024 * len(v)))
    return min(names, key=lambda nm: score[nm]), score


# ====================================================================== checks
class Checks:
    def __init__(self):
        self.n = 0

    def __call__(self, tag, ok, note=""):
        if not bool(ok):
            print("FAIL", tag, note); sys.exit(1)
        self.n += 1
        print("ok  ", tag, f"| {note}" if note != "" else "")


class LCG:
    """Fixed generator for reproducible samples."""
    def __init__(self, seed): self.s = seed
    def __call__(self, n):
        self.s = (self.s * 6364136223846793005 + 1442695040888963407) & (1 << 64) - 1
        return (self.s >> 33) % n


def refuses(f, *a):
    try:
        f(*a)
    except SpecError:
        return True
    return False


def dial_schedules():
    for name, B, U in (("A", 1, 1), ("AB", 2, 1), ("ABCD", 4, 1), ("story.AB", 2, 2), ("story.ABCD", 4, 4)):
        order = grouped_order(4, U)
        for c in compositions(8, 8):
            t, groups, k, good = {}, [], 0, True
            for beat, d in enumerate(c):
                grp = order[k:k + d]; k += d
                groups.append(grp)
                good &= len({i % B for i, _ in grp}) == d
                for z in grp:
                    t[z] = beat
            if good:
                r, w = [t[i, READ] for i in range(4)], [t[i, WRITE] for i in range(4)]
                yield name, "".join(map(str, c)), len(c), B, hold_cycles(Machine(4, B), r, w), area_over_pi(c), groups


def check_m1(ck, rows):
    print("\n## M1 schedule compiler")
    grid = [(n, B, a, b) for n in range(1, 17) for B in range(1, 9) for a in range(1, 6) for b in range(1, 9)]
    ck("M1.01 closed forms t_first and t_batched equal the cycle simulator",
       all(run_in_order(Machine(n, B, a, b), grouped_order(n, 1))[0] == t_first(n, B, a, b) and
           run_in_order(Machine(n, B, a, b), grouped_order(n, B))[0] == t_batched(n, B, a, b) == lower_bound(Machine(n, B, a, b))
           for n, B, a, b in grid), f"{len(grid)} machines; batched meets the lower bound on all")
    ck("M1.02 simple order: extra buffers are useless iff N <= B or B >= B_c = 1 + b/a",
       all((t_first(n, B, a, b) == n * a + b) == (n <= B or B >= critical_buffers(a, b)) for n, B, a, b in grid))
    ck("M1.03 N=16 B=2 a=1 b=8: batch 72, double the buffers 39, both 36; T*(6,4)=4 > ceil(12/4)=3",
       (t_batched(16, 2, 1, 8), t_first(16, 4, 1, 8), t_batched(16, 4, 1, 8), t_batched(6, 4, 1, 1), cdiv(12, 4)) == (72, 39, 36, 4, 3))
    below = [g for g in grid if g[1] >= 2 and g[0] > 1 and g[1] < critical_buffers(g[2], g[3])]
    lose = [g for g in below if t_batched(*g) < t_first(g[0], 2 * g[1], g[2], g[3])]
    strict = [g for g in grid if g[0] > g[1] and 2 * g[1] <= critical_buffers(g[2], g[3])]
    ck("M1.04 CORRECTION: 'below B_c doubling beats reordering' is false as stated; it holds strictly when N > B and 2B <= B_c",
       len(lose) > 0 and all(t_first(n, 2 * B, a, b) < t_batched(n, B, a, b) for n, B, a, b in strict),
       f"batching wins {len(lose)} of {len(below)} cases with B < B_c, e.g. (N,B,a,b)=(4,2,2,3): {t_batched(4, 2, 2, 3)} < {t_first(4, 4, 2, 3)}; amended rule {len(strict)}/{len(strict)}")
    port = [(n, B, L, P) for n in range(1, 41) for B in range(1, 13) for L in range(1, 9) for P in range(1, 6)]
    ck("M1.05 retiming law T = X_m + L + 1 equals the split-queue simulator",
       all(run_split_queues(Machine(n, B, L, 1, P, P))[0] == t_retimed(n, B, L, 1, P) for n, B, L, P in port), f"{len(port)} machines")
    ck("M1.06 x_retime's endpoint scan equals the full maximum over j",
       all(x_retime(m, B, h, P) == max(j * h + (m - j * B) // P for j in range(m // B + 1)) for m in range(0, 150, 7) for B in range(1, 9) for h in range(1, 12) for P in range(1, 9)))
    small = [(n, B, L, P) for n in range(1, 8) for B in range(1, 5) for L in range(1, 4) for P in range(1, 4)]
    ck("M1.07 ... and is optimal over ALL schedules (exhaustive state search)",
       all(_optimum(n, B, L, P) == t_retimed(n, B, L, 1, P) for n, B, L, P in small), f"{len(small)} machines")
    ck("M1.08 retiming beats doubled buffers in simple order iff X_m < m L",
       all((t_retimed(n, B, L, 1, P) < n * L + 1) == (x_retime(n - 1, B, L + 1, P) < (n - 1) * L) for n, B, L, P in port))
    tab = {}
    for L in (1, 4):
        q = lambda B, U: run_in_order(Machine(16, B, L, 1, 1, 1), grouped_order(16, U))[0]
        tab[L] = (q(4, 1), q(8, 1), q(4, 4), t_retimed(16, 4, L, 1, 1))
    example = synthesize(Machine(16, 4, 4, 1, 1, 1))
    ck("M1.09 1R+1W reversal, N=16 B=4: (simple, simple 2B, batched, retimed)", tab == {1: (17, 17, 25, 17), 4: (65, 65, 29, 23)} and example.cycles == example.bound == 23,
       f"L=1 {tab[1]}, L=4 {tab[4]}; 65/23 = {65 / 23:.2f}x")
    mach = [Machine(n, B, a, b, *p) for n in (1, 2, 3, 5, 8, 12, 16) for B in range(1, 9) for a in (1, 2, 4, 8) for b in (1, 2, 4)
            for p in ((1, 1), (2, 2), (4, 4), (2, 1), (1, 2), (FREE, FREE), (FREE, FREE, 1), (FREE, FREE, 2), (FREE, FREE, 4))]
    lin = legal = 0
    for m in mach:
        T, r, w = run_split_queues(m)
        actual, reads, writes = run_in_order(m, linearize(r, w))
        lin += actual == T
        legal += not violations(m, r, w) and not violations(m, reads, writes)
    ck("M1.10 LINEARIZATION: the split-queue schedule runs at the same speed on plain in-order issue", lin == legal == len(mach), f"{lin}/{len(mach)} machines")
    plans = [(m, synthesize(m)) for m in mach]
    sep = [p.optimal for m, p in plans if m.shared_ports == FREE]
    sha = [p.optimal for m, p in plans if m.shared_ports < FREE]
    ck("M1.11 synthesize() is legal, never beats the bound, and is certified optimal on every machine with separate ports",
       all(p.cycles >= p.bound and not violations(m, *run_in_order(m, p.order)[1:]) for m, p in plans) and all(sep) and sum(sha) == 1849,
       f"separate ports {sum(sep)}/{len(sep)}, shared ports {sum(sha)}/{len(sha)} (rest: bound not met, status unknown); actions {dict(sorted(Counter(p.action for _, p in plans).items()))}")
    say = lambda m: (lambda p: f"{p.action} T={p.cycles} H={p.hold} optimal={p.optimal} limit={p.limit}")(synthesize(m))
    ex = [say(Machine(16, 4, 1, 1, 1, 1)), say(Machine(16, 4, 4, 1, 1, 1)), say(Machine(16, 4))]
    ck("M1.12 regime switch: 1R+1W L=1 / 1R+1W L=4 / free ports", [x.split()[0] for x in ex] == ["KEEP_ORDER", "RETIME", "BATCH"], " ; ".join(ex))
    sat = [Machine(n, B, L, b, P, P) for n in (24, 40) for L in range(1, 7) for b in (1, 2) for P in (1, 2, 3) for B in [P * (L + b)]]
    ck("M1.13 SIZING: B = P(a+b) reaches the port bound; one buffer fewer is slower on long runs",
       all(saturating_buffers(m) == m.buffers and t_retimed(m.n, m.buffers, m.read_lat, m.write_lat, m.read_ports) == (m.n - 1) // m.read_ports + m.read_lat + m.write_lat for m in sat) and
       all(t_retimed(4000, m.buffers - 1, m.read_lat, m.write_lat, m.read_ports) > 3999 // m.read_ports + m.read_lat + m.write_lat for m in sat if m.buffers > 1),
       f"N=16 L=4 1R+1W: B=4 -> {t_retimed(16, 4, 4, 1, 1)}, B=5 -> {t_retimed(16, 5, 4, 1, 1)}, B=6 -> {t_retimed(16, 6, 4, 1, 1)}")
    ok = True
    for P in range(1, 5):
        for u in range(1, 5):
            for k in range(1, 4):
                B, n = P * u, P * u * k
                m = Machine(n, B, shared_ports=P)
                T, r, w = run_in_order(m, grouped_order(n, B))
                ok &= T == 2 * n // P and hold_cycles(m, r, w) == n * (B // P - 1) and port_saturation_guard(m) == (P, B > P)
    ck("M1.14 past the port count (unit latency, P|B|N) batching gives the same T and H = N(B/P-1)", ok, "P=2 B=4 N=4: T=4 H=4 (dial 2222)")
    ck("M1.15 with latency L the cap is P*L, not P: larger batches add nothing",
       all(run_in_order(Machine(64, B, L, L, shared_ports=P), grouped_order(64, B))[0] == cdiv(128, P) + L - 1 for P, L in ((1, 8), (2, 4), (2, 8), (4, 4)) for B in (P * L, 2 * P * L)),
       f"P=1 L=8 N=64, batch 1/2/4/8/16: {[run_in_order(Machine(64, B, 8, 8, shared_ports=1), grouped_order(64, B))[0] for B in (1, 2, 4, 8, 16)]}")
    ck("M1.16 all 159 dial schedules, with the expected count for each program",
       Counter(x[0] for x in rows) == {"A": 1, "AB": 8, "ABCD": 8, "story.AB": 34, "story.ABCD": 108},
       len(rows))
    front = pareto_front(rows, lambda x: x[2:6])
    ck("M1.17 Pareto front over (T, B, H, A/pi): 3 of 159, all H=0, A/pi = 43/(3B)", len(front) == 3 and all(x[4] == 0 and x[5] == Fr(43, 3 * x[3]) for x in front),
       "; ".join(f"{x[0]} {x[1]} ({x[2]},{x[3]},{x[4]},{x[5]})" for x in front))
    deps_ok = True
    for n in range(1, 13):
        for B in range(1, 7):
            for U in {1, B}:
                pos = {z: k for k, z in enumerate(grouped_order(n, U))}
                deps = [(pos[i, READ], pos[i, WRITE]) for i in range(n)] + [(pos[i, WRITE], pos[i + B, READ]) for i in range(n - B)]
                deps_ok &= len(min_barriers(deps)) + 1 == run_in_order(Machine(n, B), grouped_order(n, U))[0]
    ck("M1.18 fewest barriers (interval hitting set) + 1 = unit-latency T", deps_ok)
    line = [[int(s <= j < s + l) for j in range(5)] for s in range(5) for l in (1, 2, 3) if s + l <= 5][:7]
    C = lambda k: [[int((j - i) % k < 2) for j in range(k)] for i in range(k)]
    half = [Fr(1, 2)] * 5
    lp = all(sum(x * h for x, h in zip(r, half)) >= 1 for r in C(5)) and all(sum(r[j] * h for r, h in zip(C(5), half)) <= 1 for j in range(5))
    ck("M1.19 interval matrices are TU; C_5 is not: |det| = 2, LP = 5/2 (primal = dual = 1/2 vector), integer optimum 3",
       totally_unimodular(line) and not totally_unimodular(C(5)) and abs(det(C(5))) == 2 and lp and min_barriers_cyclic(5, [(i, 2) for i in range(5)]) == (3, False))
    ck("M1.20 a ring alone does not break TU: C_4 is TU, C_3 and C_5 are not, so the wrap flag is conservative", totally_unimodular(C(4)) and not totally_unimodular(C(3)))
    g, bad, lin_n = LCG(5), 0, 0
    for _ in range(1500):
        n = 3 + g(5)
        arcs = [(g(n), 1 + g(n)) for _ in range(1 + g(6))]
        brute = next(k for k in range(n + 1) if any(all(any((p - s) % n < l for p in S) for s, l in arcs) for S in itertools.combinations(range(n), k)))
        z = min_barriers_cyclic(n, arcs)
        bad += z[0] != brute; lin_n += z[1]
    ck("M1.21 cyclic barrier placement (cut + greedy, no LP) equals brute force", bad == 0, f"1500 random rings, {lin_n} linear, {1500 - lin_n} wrapped")
    ck("M1.22 guards refuse bad machines", refuses(Machine, 0, 1) and refuses(Machine, 4, 2, True) and refuses(Machine, 4, 2, 1.5) and refuses(min_barriers, [(3, 3)]))


def _optimum(n, B, L, P):
    """Breadth-first over (reads issued, in-flight by age, ready, writes issued): true minimum, write latency 1."""
    front = {(0, (0,) * L, 0, 0)}
    seen, t = set(front), 0
    while True:
        nxt = set()
        for r, fl, rdy, w in front:
            if w == n:
                return t
            for x in range(min(P, n - r, B - r + w) + 1):
                for y in range(min(P, rdy) + 1):
                    pipe = (x,) + fl
                    s = (r + x, pipe[:L - 1] + (0,), rdy - y + pipe[L - 1], w + y)
                    if s not in seen:
                        seen.add(s); nxt.add(s)
        front, t = nxt, t + 1


def check_m2(ck, rows):
    print("\n## M2 max-plus verifier")
    g = LCG(2)
    prof = []
    for _ in range(200):
        n = 1 + g(20)
        prof.append(([1 + g(9) for _ in range(n)], [1 + g(9) for _ in range(n)], 1 + g(6)))
    ck("M2.01 recurrence = independent longest-path solver, in-order and free issue", all(maxplus(a, b, B, o) == longest_path(a, b, B, o) for a, b, B in prof for o in (True, False)), "200/200 random profiles, both modes")
    ck("M2.02 serial-port collapse: simple order on any B >= 2 = free issue on exactly 2", all(maxplus(a, b, B) == maxplus(a, b, 2, False) for a, b, _ in prof for B in (2, 3, 4, 9)))
    ck("M2.03 monotone and non-expansive: one transfer slower by d delays the end by at most d (fixed order)",
       all(0 <= maxplus(a[:k] + [a[k] + 5] + a[k + 1:], b, B)[2] - maxplus(a, b, B)[2] <= 5 for a, b, B in prof for k in range(len(a))))
    agree = legal = tried = 0
    for _ in range(6000):
        m = Machine(2 + g(7), 1 + g(4), 1 + g(4), 1 + g(2), 1 + g(2), 1 + g(2), 1 + g(4))
        _, r, w = run_split_queues(m)
        r, w = list(r), list(w)
        for _ in range(g(3)):
            q = (r, w)[g(2)]; q[g(m.n)] += (-1, 1)[g(2)]
        v = not violations(m, r, w)
        tried += 1; legal += v; agree += v == replay_ok(m, r, w)
    ck("M2.04 violations() = independent cycle replay on perturbed schedules", agree == tried and 0 < legal < tried, f"{tried} schedules, {legal} legal, {tried - legal} rejected")
    tr = [stall_tree(4, B, U) for B, U in ((1, 1), (2, 1), (4, 1), (2, 2), (4, 4))]
    tot = [sum(x[i] for x in tr) for i in range(4)]
    ck("M2.05 dial choice tree: 602 states, blkAsk - blkWait = J is 224 - 224 = 0", tot == [602, 224, 224, 0])
    many = [stall_tree(n, B, U, L, P) for n in (1, 2, 3, 4) for B in (1, 2, 3, 4) for U in {1, B} for L in (1, 2, 3) for P in (1, 2, FREE)]
    ck("M2.06 LAW blkAsk - blkWait = J on every machine tried", all(x[1] - x[2] == x[3] for x in many), f"{len(many)} machines, J from {min(x[3] for x in many)} to {max(x[3] for x in many)}")
    voluntary = []
    for _, _, _, B, _, _, groups in rows:
        # Under unit latency, a wait is voluntary if the next tile could use a different buffer.
        voluntary.append(sum(next_group[0][0] % B not in {i % B for i, _ in group}
                             for group, next_group in itertools.pairwise(groups)))
    W, V = sum(row[2] for row in rows), sum(voluntary)
    counts = voluntary.count(0)
    ck("M2.07 unit-latency dial runs have blkWait - blkAsk = early waits",
       (W, V, counts) == (833, 525, 5), f"summed over 159 runs {W} - {W - V} = {V}; equal in {counts} runs")
    runs = []
    for _ in range(4000):
        B, L, P, n = 1 + g(4), 1 + g(5), (1, 2, FREE)[g(3)], 1 + g(8)
        runs.append((L, stall_run(grouped_order(n, (1, B)[g(2)]), B, L, P, lambda: g(4) > 0)))
    ck("M2.08 run identity at any latency: early waits = blkWait - blkAsk + bubbles", all(e == w - a + j for _, (a, w, e, j) in runs) and all(j == 0 for L, (_, _, _, j) in runs if L == 1),
       f"4000 random runs; without the bubble term it fails on {sum(e != w - a for _, (a, w, e, j) in runs)}")
    print("     latency jitter: read latency 4 + uniform{0..J}, N=256, 1R+1W, mean cycles of 20 runs")
    print("       B    J  order for L=4  order for L=4+J  split queues  split gain over the better order")
    never, zero, gain = True, True, {}
    for B in (4, 8, 16):
        for J in (0, 2, 8, 32):
            m = Machine(256, B, 4, 1, 1, 1)
            orders = [linearize(*run_split_queues(Machine(256, B, A, 1, 1, 1))[1:]) for A in (4, 4 + J)]
            tot = [0, 0, 0]
            for _ in range(20):
                lat = [4 + g(J + 1) for _ in range(m.n)]
                t = [run_in_order(m, o, lat)[0] for o in orders] + [run_split_queues(m, lat)[0]]
                never &= t[2] <= min(t); tot = [x + y for x, y in zip(tot, t)]
            gain[B, J] = Fr(min(tot[:2]) - tot[2], min(tot[:2])); zero &= J > 0 or gain[B, J] == 0
            print(f"     {B:>3} {J:>4} {tot[0] / 20:>14.2f} {tot[1] / 20:>16.2f} {tot[2] / 20:>13.2f} {100 * float(gain[B, J]):>10.2f}%")
    ck("M2.09 planning the fixed order for WORST-CASE latency recovers most of what split queues would give", never and zero and max(gain.values()) < Fr(12, 100),
       f"split queues never slower in any run; largest gain {100 * float(max(gain.values())):.1f}%")


def check_m3(ck):
    print("\n## M3 prefetch sizer")
    ck("M3.01 slow clock R=4: L=4/8/12 -> B=2/3/4", [buffers_for_stride(L, 4) for L in (4, 8, 12)] == [2, 3, 4])
    ck("M3.02 stride rule = sizer on long periodic streams", all(size_prefetch([L + i * R for i in range(40)], L) == buffers_for_stride(L, R) for L in range(1, 20) for R in range(1, 10)), "171 (L,R) pairs")
    g, same, implied, gap, feas = LCG(3), 0, 0, 0, 0
    for _ in range(5000):
        n, t, rel = 2 + g(12), g(8), []
        for _ in range(n):
            t += g(5); rel.append(t)
        B, L, P = 1 + g(5), 1 + g(6), (1, 2, FREE)[g(3)]
        ok = prefetch(rel, B, L, P)[0] is not None
        mg = release_margin(rel, B, L)
        same += ok == prefetch_backward_ok(rel, B, L, P); feas += ok
        implied += not ok or mg is None or mg >= 0
        gap += not ok and (mg is None or mg >= 0)
    ck("M3.03 forward plan = backward feasibility test", same == 5000, f"5000 random streams, {feas} feasible")
    ck("M3.04 CORRECTION: the margin min(b[i+B]-b[i]-L-1) >= 0 is necessary but not sufficient", implied == 5000 and gap > 0, f"{gap} streams pass the margin test and still stall (start-up or ports)")
    burst = [10] * 4 + [12] * 4
    ck("M3.05 burst witness: margin 0, yet one port stalls", release_margin(burst, 4, 1) == 0 and prefetch(burst, 4, 1)[0] is not None and prefetch(burst, 4, 1, 1)[0] is None, prefetch(burst, 4, 1, 1)[1])
    ck("M3.06 ... and the sizer finds the right count for each port budget", [size_prefetch(burst, 1, P) for P in (1, 2, FREE)] == [7, 6, 4], "P=1/2/free -> B=7/6/4")
    ck("M3.07 guards", refuses(prefetch, [3, 2], 1, 1) and refuses(prefetch, [], 1, 1) and size_prefetch([1, 5, 9], 4) is None)


def check_register(ck):
    try:
        text = Path(__file__).with_name("dial_register.txt").read_text(encoding="utf8")
    except FileNotFoundError:
        print("SKIP M4.01-M4.04: optional dial_register.txt is absent")
        return encode([[7] + [0] * (CH - 1), [0] * CH])

    rows = [[ord(c) - 0x2800 for c in m] for m in re.findall("^([\u2800-\u28ff]{20})", text, re.M)]
    raw = bytes(x for r in rows for x in r)
    pay, blob = codec_payload(rows), encode(rows)
    ck("M4.01 register round trip, bit exact", decode(blob) == rows and encode(decode(blob)) == blob, f"{len(rows)} rows x {CH} channels, {sum(x.bit_count() for x in raw)} events")
    ck("M4.02 size: 2,580 B -> 1,019 B payload (masks 323 + cells 696), 1,031 B framed", (len(raw), len(pay), cdiv(len(rows) * CH, 8), len(pay) - cdiv(len(rows) * CH, 8), len(blob)) == (2580, 1019, 323, 696, 1031), f"{len(raw) / len(pay):.2f}x payload, {len(raw) / len(blob):.2f}x framed")
    ck("M4.03 the register has 129 rows; 129 x 20 = 2580", len(rows) == 129)
    order = (0, 3, 1, 4, 2, 5, 6, 7)
    slots = [sum((r[c] >> o & 1) << c for c in range(CH)) for r in rows for o in order]
    used, live = sum(x > 0 for x in slots), sum(any(r) for r in rows)
    alt = {"slot bitmap + 20-bit slot masks": cdiv(len(slots), 8) + cdiv(used * CH, 8), "row bitmap + 20-bit masks + cells": cdiv(len(rows), 8) + cdiv(live * CH, 8) + 696, "zlib -9 of raw cells": len(zlib.compress(raw, 9))}
    ck("M4.04 HONEST BASELINE: general compression is smaller here; the only case for the mask codec is a simple bounded decoder (not timed)", alt["zlib -9 of raw cells"] < len(pay), alt)
    p = 1038 / (len(raw) * 8)
    print(f"     order-0 entropy of the event bits: {-(p * math.log2(p) + (1 - p) * math.log2(1 - p)) * len(raw):.0f} B")
    return blob


def check_m4(ck, rows):
    print("\n## M4 trace codec and telemetry")
    blob = check_register(ck)
    g, ok, worst = LCG(4), True, 0
    for t in range(400):
        z = [[1 + g(255) if g(100) < t % 101 else 0 for _ in range(CH)] for _ in range(g(12))]
        e = encode(z)
        ok &= decode(e) == z; worst = max(worst, len(e) - CH * len(z))
    ck("M4.05 random traces at every density round-trip; growth never exceeds the 12-byte frame", ok and worst == 12)
    flips = sum(refuses(decode, blob[:i] + bytes([blob[i] ^ 1 << b]) + blob[i + 1:]) for i in range(len(blob)) for b in range(8))
    cuts = sum(refuses(decode, blob[:i]) for i in range(len(blob)))
    ck("M4.06 every single-bit flip and every truncation is refused", flips == 8 * len(blob) and cuts == len(blob), f"{flips} flips, {cuts} truncations")
    z = codec_payload([[0] * CH, [7] + [0] * 19])
    seal = lambda b: b + struct.pack("<I", zlib.crc32(b))
    head = HEAD.pack(b"BD", 1, CH, 2)
    ck("M4.07 non-canonical bodies with a valid CRC are refused", decode(seal(head + z)) == [[0] * CH, [7] + [0] * 19] and refuses(decode, seal(head + z[:-1] + b"\0")) and refuses(decode, seal(head + z + b"\1")) and refuses(encode, [[0] * 19]) and refuses(encode, [[256] + [0] * 19]))

    w = lambda s: tuple(map(int, s))
    U, V = (-3, 1, 2), (-2, -1, 3)
    ck("M4.08 PTE pair: equal sums and squares, unequal cubes", [[sum(x ** k for x in q) for k in (1, 2, 3)] for q in (U, V)] == [[0, 14, -18], [0, 14, 18]])
    ctr = lambda s, c: set(x - c for x in backlog(w(s))[1:-1])
    a, b = ctr("113112", 4), ctr("121131", 4)
    c, d = ctr("2141", 4), ctr("1412", 4)
    e, f = ctr("13112", 4), ctr("21131", 4)
    ck("M4.09 the pair is the whole difference between the colliding backlogs", all({tuple(sorted(x - y)), tuple(sorted(y - x))} == {U, V} for x, y in ((a, b), (c, d), (e, f))))
    pairs = [("2141", "1412"), ("13112", "21131"), ("113112", "121131")]
    vals = [area_over_pi(w(x)) for x, _ in pairs]
    ck("M4.10 second-moment telemetry collides exactly", all(moments(w(x)) == moments(w(y)) and area_over_pi(w(x)) == area_over_pi(w(y)) for x, y in pairs) and vals[2] == Fr(5657, 486), f"A/pi = {', '.join(map(str, vals))}")
    ck("M4.11 ... and 8A/pi = T + (5/4)W1 + (25/64)W2 at N=8", all(8 * area_over_pi(c) == len(c) + Fr(5, 4) * moments(c)[1] + Fr(25, 64) * moments(c)[2] for c in compositions(8, 4)))
    ck("M4.12 box + extremum separates all three pairs", all(same_trace(w(x), w(y)) == "DIFFERENT" for x, y in pairs))
    hit = {}
    for n in range(8, 14):
        cls = defaultdict(list)
        for c in compositions(n, 4):
            cls[enclosure(c)].append(c)
        hit[n] = [v for v in cls.values() if len(v) > 1]
    ex = min(hit[13])
    ck("M4.13 CORRECTION: box + extremum is not injective either; with at most 4 transfers per beat it first fails at 13 transfers", [len(hit[n]) for n in range(8, 14)] == [0, 0, 0, 0, 0, 4], f"e.g. {''.join(map(str, ex[0]))} / {''.join(map(str, ex[1]))} -> {same_trace(*ex[:2])}")
    thue = [[j for j in range(2 ** (k + 1)) if j.bit_count() % 2 == s] for k in range(1, 7) for s in (0, 1)]
    ck("M4.14 adding moments never fixes it: Prouhet sets match every moment up to k, for k = 1..6",
       all(all(sum(x ** e for x in thue[2 * i]) == sum(x ** e for x in thue[2 * i + 1]) for e in range(i + 2)) and sum(x ** (i + 2) for x in thue[2 * i]) != sum(x ** (i + 2) for x in thue[2 * i + 1]) for i in range(6)))
    sg, pr, H = defaultdict(list), defaultdict(list), True
    for program, rhythm, _, _, hold, _, groups in rows:
        q = [(sum(d == READ for _, d in group), sum(d == WRITE for _, d in group)) for group in groups]
        signed = tuple(x - y for x, y in q)
        sg[program, signed].append(rhythm)
        pr[program, tuple(q)].append(rhythm)
        H &= sum(itertools.accumulate(signed)) == hold + 4
    clash = [v for v in sg.values() if len(v) > 1]
    ck("M4.15 CORRECTION: signed #I-#O fixes H but is not lossless; the pair (#I, #O) is", H and len(clash) == 9 and all(len(v) == 1 for v in pr.values()), f"{len(clash)} signed clashes in the 159, e.g. story.ABCD {'/'.join(min(clash))}; pair clashes 0")


def check_m5(ck):
    print("\n## M5 credit arbiter and bank guard")
    arb = CreditArbiter(8, 5)
    word = [int(arb.grant() == "A") for _ in range(13)]
    err = Counter(service_error([int(i in c) for i in range(13)], 8, 13) for c in itertools.combinations(range(13), 8))
    ck("M5.01 8:5 word has service error 12/13, the least of all 1,287 frames; exactly its 13 rotations reach it",
       service_error(word, 8, 13) == Fr(12, 13) == min(err) and err[Fr(12, 13)] == 13 and sum(err.values()) == 1287, "".join("BA"[x] for x in word) + f"; block 8+5 gives {service_error([1] * 8 + [0] * 5, 8, 13)}")
    ok = True
    for m in range(2, 40):
        for p in range(1, m):
            if math.gcd(p, m) == 1:
                q = CreditArbiter(p, m - p)
                z = [int(q.grant() == "A") for _ in range(3 * m)]
                gaps = [j - i for i, j in itertools.pairwise([k for k, x in enumerate(z) if x])]
                ok &= service_error(z, p, m) == Fr(m - 1, m) and sum(z) == 3 * p and max(gaps) == cdiv(m, p)
    ck("M5.02 any coprime ratio: error (m-1)/m, exact share, longest wait ceil(m/p)", ok, "all p:q with p+q < 40; the golden ratio is not special")
    g, arb, waste, both, ga, idle = LCG(6), CreditArbiter(8, 5), 0, [], 0, 0
    for _ in range(20000):
        a, b = g(10) < 7, g(10) < 7
        x = arb.grant(a, b)
        waste += (a or b) != (x is not None); idle += (x == "A" and not a) + (x == "B" and not b)
        if a and b:
            both.append(int(x == "A"))
    ck("M5.03 with random requests: no slot wasted, no idle client granted, contended slots still within 12/13", waste == idle == 0 and service_error(both, 8, 13) == Fr(12, 13), f"{len(both)} contended of 20000 slots")
    M = 32
    win = [M - len({golden_bank(k + o, M) for k in range(M)}) for o in range(4000)]
    ck("M5.04 golden angle on 32 banks, unit stride: 2-5 lost banks in every 32-access window; low bits lose 0", (min(win), max(win)) == (2, 5) and all(len({(k + o) % M for k in range(M)}) == M for o in range(64)))
    P2 = [1 << i for i in range(9)]
    mean = lambda nm, ss: Fr(sum(bank_stalls(nm, s, M) for s in ss), 1024 * len(ss))
    t = {lab: [float(round(mean(nm, ss), 3)) for nm in BANK_MAPS] for lab, ss in (("unit", [1]), ("2^0..2^8", P2), ("1..256", list(range(1, 257))))}
    ck("M5.05 stalls per access (low bits, xor fold, golden)", t["2^0..2^8"] == [16.643, 0.113, 1.32], t)
    bad = [float(round(Fr(bank_stalls("xor_fold", s, M), 1024), 2)) for s in (31, 33, 62, 66)]
    ck("M5.06 GUARD: xor fold is no default either; strides 31, 33, 62, 66 collapse it and its all-stride mean is the worst", min(bad) > 10 and t["1..256"][1] == max(t["1..256"]), f"stalls/access {bad}")
    pick = {str(s): bank_guard(s, M)[0] for s in ([1], [1, 3, 33], P2, [1, 32, 33])}
    ck("M5.07 bank_guard picks by measurement", pick == {"[1]": "low_bits", "[1, 3, 33]": "low_bits", str(P2): "xor_fold", "[1, 32, 33]": "xor_fold"}, pick)
    v = bank_guard([1, 32, 33], M)[1]
    print(f"     mixed strides 1,32,33 have no good map: worst stalls/access low bits {float(v['low_bits'][0]):.2f}, xor fold {float(v['xor_fold'][0]):.2f}")
    ck("M5.08 odd strides never stall on low bits, so prefer changing the stride", all(bank_stalls("low_bits", s, M) == 0 for s in range(1, 256, 2)) and all(bank_stalls("low_bits", s, M) > 0 for s in range(2, 257, 2)))


def main():
    print("dial_scheduler_ref.py: exact model checks; no hardware was timed")
    ck = Checks()
    rows = list(dial_schedules())
    check_m1(ck, rows)
    check_m2(ck, rows)
    check_m3(ck)
    check_m4(ck, rows)
    check_m5(ck)
    print(f"\nALL {ck.n} CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
