// Independent replay of a dual-certificate stream (written from scratch; shares no code
// with the search tool).
//
// Input: a binary factor file (.fac) of a <m,k,n> decomposition valid mod 2, and a stream of
// lines "mode g hex" where hex is a tensor lambda (bit x = entry (i*b + j)*c + l, most
// significant 64-bit word first).  For each line we check
//   (1) J_D^T lambda = 0      : <lambda, e_i (x) v_r (x) w_r> = <lambda, u_r (x) e_j (x) w_r>
//                               = <lambda, u_r (x) v_r (x) e_l> = 0 for all r, i, j, l;
//   (2) <lambda, b> = 1       : b = (D - T)/2 mod 2 recomputed from the factors;
//   (3) g^T flatten_mode(lambda) = 0 : lambda annihilates g (x) Q for every Q.
// and (4) that every g in 1 .. 2^dim - 1 occurs exactly once for the mode.
// (1)-(3) imply that no element of the coset b + im J_D has mode flattening g (x) Q, i.e.
// mu_mode(D) >= 2 once (4) holds.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

using std::size_t;
using std::vector;

struct Bits {
    vector<uint64_t> w;
    explicit Bits(size_t n = 0) : w((n + 63) / 64, 0) {}
    void set(size_t x) { w[x / 64] |= uint64_t{1} << (x % 64); }
    bool get(size_t x) const { return (w[x / 64] >> (x % 64)) & 1u; }
};

static int parity_and(const Bits& a, const Bits& b) {
    uint64_t s = 0;
    for (size_t i = 0; i < a.w.size(); i++) s ^= a.w[i] & b.w[i];
    return __builtin_parityll(s);
}

static int hexval(char ch) {
    if (ch >= '0' && ch <= '9') return ch - '0';
    if (ch >= 'a' && ch <= 'f') return ch - 'a' + 10;
    if (ch >= 'A' && ch <= 'F') return ch - 'A' + 10;
    return -1;
}

int main(int argc, char** argv) {
    if (argc != 4) { std::fprintf(stderr, "usage: verify_cert <file.fac> <mode> <certs>\n"); return 2; }
    const int want_mode = std::atoi(argv[2]);
    FILE* f = std::fopen(argv[1], "r");
    if (!f) return 2;
    long hdr[7];
    for (long& h : hdr) if (std::fscanf(f, "%ld", &h) != 1) return 3;
    const size_t m = static_cast<size_t>(hdr[0]), k = static_cast<size_t>(hdr[1]), n = static_cast<size_t>(hdr[2]);
    const size_t R = static_cast<size_t>(hdr[5]);
    const size_t a = m * k, b = k * n, c = m * n, nt = a * b * c;
    auto at = [&](size_t i, size_t j, size_t l) { return (i * b + j) * c + l; };
    vector<vector<int>> U(R, vector<int>(a)), V(R, vector<int>(b)), W(R, vector<int>(c));
    for (size_t r = 0; r < R; r++) {
        for (auto* vec : {&U[r], &V[r], &W[r]})
            for (int& x : *vec) { long t; if (std::fscanf(f, "%ld", &t) != 1) return 3; x = static_cast<int>(((t % 2) + 2) % 2); }
    }
    std::fclose(f);
    vector<long> D(nt, 0), T(nt, 0);
    for (size_t i = 0; i < m; i++) for (size_t j = 0; j < k; j++) for (size_t l = 0; l < n; l++)
        T[at(i * k + j, j * n + l, i * n + l)] += 1;
    for (size_t r = 0; r < R; r++)
        for (size_t i = 0; i < a; i++) if (U[r][i]) for (size_t j = 0; j < b; j++) if (V[r][j])
            for (size_t l = 0; l < c; l++) if (W[r][l]) D[at(i, j, l)] += 1;
    Bits bdef(nt);
    for (size_t x = 0; x < nt; x++) {
        long diff = D[x] - T[x];
        if (diff % 2 != 0) { std::printf("FAIL not a mod-2 decomposition\n"); return 1; }
        if (((diff / 2) % 2 + 2) % 2) bdef.set(x);
    }
    vector<Bits> rows;  // rows of J_D^T
    for (size_t r = 0; r < R; r++) {
        for (size_t i = 0; i < a; i++) { Bits z(nt); for (size_t j = 0; j < b; j++) if (V[r][j]) for (size_t l = 0; l < c; l++) if (W[r][l]) z.set(at(i, j, l)); rows.push_back(z); }
        for (size_t j = 0; j < b; j++) { Bits z(nt); for (size_t i = 0; i < a; i++) if (U[r][i]) for (size_t l = 0; l < c; l++) if (W[r][l]) z.set(at(i, j, l)); rows.push_back(z); }
        for (size_t l = 0; l < c; l++) { Bits z(nt); for (size_t i = 0; i < a; i++) if (U[r][i]) for (size_t j = 0; j < b; j++) if (V[r][j]) z.set(at(i, j, l)); rows.push_back(z); }
    }
    const size_t dim = want_mode == 1 ? a : want_mode == 2 ? b : c;
    const size_t rest = nt / dim;
    auto pos = [&](size_t p, size_t q) -> size_t {
        if (want_mode == 1) return at(p, q / c, q % c);
        if (want_mode == 2) return at(q / c, p, q % c);
        return at(q / b, q % b, p);
    };
    const size_t total = (size_t{1} << dim) - 1;
    vector<unsigned char> seen(total + 1, 0);
    FILE* cf = std::fopen(argv[3], "r");
    if (!cf) return 2;
    size_t lines = 0, bad = 0, dup = 0;
    vector<char> buf(nt / 4 + 256);
    int md; unsigned long long g;
    const std::string fmt = "%d %llu %" + std::to_string(buf.size() - 1) + "s";
    while (std::fscanf(cf, fmt.c_str(), &md, &g, buf.data()) == 3) {
        lines++;
        const size_t len = std::strlen(buf.data());
        if (md != want_mode || g == 0 || g > total || len * 4 < nt) { bad++; continue; }
        Bits lam(nt);
        for (size_t t = 0; t < len; t++) {
            int hv = hexval(buf[len - 1 - t]);
            if (hv < 0) { bad++; break; }
            for (size_t q = 0; q < 4; q++) if ((hv >> q) & 1) { size_t x = 4 * t + q; if (x < nt) lam.set(x); else bad++; }
        }
        bool ok = parity_and(lam, bdef) == 1;
        for (size_t t = 0; ok && t < rows.size(); t++) if (parity_and(lam, rows[t])) ok = false;
        for (size_t q = 0; ok && q < rest; q++) {
            int s = 0;
            for (size_t p = 0; p < dim; p++) if ((g >> p) & 1u) s ^= lam.get(pos(p, q)) ? 1 : 0;
            if (s) ok = false;
        }
        if (!ok) bad++;
        if (seen[g]) dup++;
        seen[g] = 1;
    }
    std::fclose(cf);
    size_t missing = 0;
    for (size_t g2 = 1; g2 <= total; g2++) if (!seen[g2]) missing++;
    std::printf("mode %d lines %zu bad %zu duplicates %zu missing %zu => %s\n", want_mode, lines, bad, dup, missing,
                (bad == 0 && dup == 0 && missing == 0) ? "ALL CERTIFICATES VALID: mu >= 2" : "FAIL");
    return (bad == 0 && dup == 0 && missing == 0) ? 0 : 1;
}
