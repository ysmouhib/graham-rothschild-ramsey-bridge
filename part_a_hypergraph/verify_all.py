"""
Standalone zero-float pure-stdlib verifier for all certificates in certificates/.

Design constraints enforced:
  - Python standard library only
  - ZERO floating-point literals, ZERO float() calls, ZERO true division (/)
  - ZERO imports from scripts/
"""

from __future__ import annotations

import hashlib
import itertools
import json
import sys
from pathlib import Path
from typing import Any, Dict, List, Tuple


DEFAULT_CERT_DIR = Path(__file__).resolve().parent.joinpath("certificates")


def int_comb(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    if k > n - k:
        k = n - k
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= n - k + i
        den *= i
    return num // den


def int_perm(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    res = 1
    for i in range(k):
        res *= n - i
    return res


def ilog2(n: int) -> int:
    if n <= 0:
        return 0
    return n.bit_length() - 1


def phi_sum(k: int) -> int:
    total = 0
    for j in range(1, k + 1):
        total += ilog2(j)
    return total


def phi_closed(k: int) -> int:
    h = ilog2(k + 1)
    return h * (k + 1) - (1 << (h + 1)) + 2


def compute_h_and_e(a: Tuple[int, ...]) -> Tuple[int, Tuple[int, ...]]:
    memo: Dict[Tuple[int, ...], Tuple[int, Tuple[int, ...]]] = {}
    r = len(a)

    def rec(vec: Tuple[int, ...]) -> Tuple[int, Tuple[int, ...]]:
        if vec in memo:
            return memo[vec]
        h_val = 1
        e_vals = [0] * r
        for d in range(r):
            if vec[d] >= 1:
                nxt = list(vec)
                nxt[d] -= 1
                hc, ec = rec(tuple(nxt))
                h_val += hc
                for c in range(r):
                    e_vals[c] += ec[c] + (hc if c == d else 0)
        res = (h_val, tuple(e_vals))
        memo[vec] = res
        return res

    return rec(a)


def verify_manifest(cert_dir: Path) -> Dict[str, Any]:
    manifest_path = cert_dir.joinpath("manifest.json")
    if not manifest_path.is_file():
        raise AssertionError(f"Missing manifest: {manifest_path}")
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    entries = manifest.get("certificates")
    if not isinstance(entries, dict) or not entries:
        raise AssertionError("Manifest missing certificates dictionary")

    loaded: Dict[str, Any] = {}
    for fname, meta in entries.items():
        fpath = cert_dir.joinpath(fname)
        if not fpath.is_file():
            raise AssertionError(f"Missing certificate file: {fpath}")
        raw = fpath.read_bytes()
        if len(raw) != meta["bytes"]:
            raise AssertionError(f"Byte length mismatch for {fname}")
        digest = hashlib.sha256(raw).hexdigest()
        if digest != meta["sha256"]:
            raise AssertionError(f"SHA-256 mismatch for {fname}")
        loaded[fname] = json.loads(raw.decode("utf-8"))
    return loaded


def verify_cert_01(cert: Dict[str, Any]) -> None:
    phi_table = cert["phi_table"]
    if len(phi_table) != 64:
        raise AssertionError("Expected 64 entries in phi_table")
    for row in phi_table:
        k = row["k"]
        expected = phi_sum(k)
        if row["phi"] != expected or expected != phi_closed(k):
            raise AssertionError(f"phi mismatch at k={k}")

    for section in ("diagonal_bounds", "offdiagonal_bounds"):
        for entry in cert[section]:
            s = entry["s"]
            n = entry["n"]
            m = entry["m"]
            qn = entry["q_num"]
            qd = entry["q_den"]
            if not (isinstance(qn, int) and isinstance(qd, int) and 0 < qn < qd):
                raise AssertionError(f"Invalid rational q in {section}: {(qn, qd)}")
            ph = phi_sum(s - 1)
            c_n1 = int_comb(n - 1, 2)
            if entry["phi_s_minus_1"] != ph:
                raise AssertionError(f"phi(s-1) mismatch for s={s}")
            if entry["comb_n_minus_1_2"] != c_n1:
                raise AssertionError(f"C(n-1, 2) mismatch for n={n}")
            term1 = 2 * int_comb(m, n - 1) * pow(qd - qn, c_n1) * pow(qd, ph)
            term2 = int_perm(m, s - 1) * pow(qn, ph) * pow(qd, c_n1)
            rhs = pow(qd, c_n1 + ph)
            if not (term1 + term2 < rhs):
                raise AssertionError(f"First-moment inequality failed for (s={s}, n={n}, m={m})")

    w = cert["constructive_small_witness"]
    m = w["m"]
    s = w["s"]
    n1 = w["n1"]
    n2 = w["n2"]
    col_map = {}
    for i in range(m):
        for j in range(i + 1, m):
            key = f"{i},{j}"
            val = w["coloring"][key]
            if val not in (0, 1, 2):
                raise AssertionError(f"Invalid partition color {val} at {key}")
            col_map[(i, j)] = val

    for sub in itertools.combinations(range(m), n1 - 1):
        if all(col_map[(sub[a], sub[b])] in (0, 2) for a in range(len(sub)) for b in range(a + 1, len(sub))):
            raise AssertionError(f"Found forbidden (E1 u Fm) clique {sub}")
    for sub in itertools.combinations(range(m), n2 - 1):
        if all(col_map[(sub[a], sub[b])] in (0, 1) for a in range(len(sub)) for b in range(a + 1, len(sub))):
            raise AssertionError(f"Found forbidden (E1 u Fp) clique {sub}")

    def tree_edges(seq: Tuple[int, ...]) -> List[Tuple[Tuple[int, int], int]]:
        if not seq:
            return []
        p_pos = 0
        for idx in range(1, len(seq)):
            if seq[idx] > seq[p_pos]:
                p_pos = idx
        p_val = seq[p_pos]
        res: List[Tuple[Tuple[int, int], int]] = []
        for idx in range(0, p_pos):
            u, v = seq[idx], p_val
            res.append(((u, v) if u < v else (v, u), 1))
        for idx in range(p_pos + 1, len(seq)):
            u, v = seq[idx], p_val
            res.append(((u, v) if u < v else (v, u), 2))
        res.extend(tree_edges(seq[:p_pos]))
        res.extend(tree_edges(seq[p_pos + 1:]))
        return res

    for seq in itertools.permutations(range(m), s - 1):
        reqs = tree_edges(seq)
        if all(col_map[pair] == req_col for pair, req_col in reqs):
            raise AssertionError(f"Found forbidden chiral Max-Cartesian C_3 jump sequence {seq}")


def verify_cert_02(cert: Dict[str, Any]) -> None:
    for row in cert["naive_exponent_comparison"]:
        r = row["r"]
        h1, _ = compute_h_and_e((1,) * r)
        h2, _ = compute_h_and_e((2,) * r)
        if row["H_s_minus_3"] != h1 or row["H_s_minus_2"] != h2:
            raise AssertionError(f"Naive exponent comparison mismatch at r={r}")

    for section in ("diagonal_r_colors_s4", "offdiagonal_4_n", "offdiagonal_5_n", "offdiagonal_4_4_n"):
        for entry in cert[section]:
            s = tuple(entry["s"])
            r = len(s)
            a = tuple(sc - 3 for sc in s)
            if list(a) != entry["a"]:
                raise AssertionError(f"a_c != s_c - 3 for s={s}")
            h_val, e_vals = compute_h_and_e(a)
            if entry["H"] != h_val or entry["V"] != h_val + 1 or entry["E"] != list(e_vals):
                raise AssertionError(f"DP mismatch for s={s}")
            caps = [e_vals[c] + a[c] for c in range(r)]
            if entry["caps"] != caps or entry["sum_caps_plus_1"] != sum(caps) + 1:
                raise AssertionError(f"caps mismatch for s={s}")
            w = entry["weights"]
            if len(w) != r or any(wc < 1 for wc in w):
                raise AssertionError(f"Invalid weights for s={s}")
            d_val = sum(w)
            w_min = min(w)
            if entry["D"] != d_val or entry["w_min"] != w_min:
                raise AssertionError(f"Weight sum/min mismatch for s={s}")
            U = int(entry["U_str"])
            if U.bit_length() != entry["U_bitlen"]:
                raise AssertionError(f"U bitlen mismatch for s={s}")
            P = 1
            for c in range(r):
                P *= pow(w[c], caps[c])
            Q = pow(d_val, sum(caps) + 1)
            V = h_val + 1
            den = w_min * P
            if not ((V + 1) * Q <= U * den and (U - 1) * den < (V + 1) * Q):
                raise AssertionError(f"Ceiling inequality failed for s={s}")


def verify_ramsey_graph_exact(edges: List[List[int]], nv: int, clique_limit: int, indep_limit: int) -> bool:
    adj = [0] * nv
    seen = set()
    for edge in edges:
        if len(edge) != 2:
            return False
        u, v = edge[0], edge[1]
        if not (0 <= u < v < nv) or (u, v) in seen:
            return False
        seen.add((u, v))
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    all_mask = (1 << nv) - 1
    nonadj = [(all_mask ^ adj[u] ^ (1 << u)) for u in range(nv)]

    def has_clique(mask_arr: List[int], k: int) -> bool:
        def search(cand: int, needed: int) -> bool:
            if needed == 0:
                return True
            if cand.bit_count() < needed:
                return False
            c = cand
            while c:
                lsb = c & -c
                v = lsb.bit_length() - 1
                c ^= lsb
                cand &= ~(1 << v)
                if cand.bit_count() + 1 < needed:
                    break
                if search(cand & mask_arr[v], needed - 1):
                    return True
            return False

        return search(all_mask, k)

    return (not has_clique(adj, clique_limit)) and (not has_clique(nonadj, indep_limit))


def check_fu2_n5_unsat() -> bool:
    # Backtrack over colors of nonempty subsets of [0..4] (masks 1..31)
    # Must show no avoiding 2-coloring exists.
    colors = [-1] * 32
    pairs_by_union = {u: [] for u in range(1, 32)}
    for a in range(1, 32):
        for b in range(a + 1, 32):
            if (a & b) == 0:
                pairs_by_union[a | b].append((a, b))

    # Order masks from small to large size cleanly
    masks = sorted(range(1, 32), key=lambda x: (x.bit_count(), x))
    # Force colors[1] = 0 by symmetry
    def dfs(idx: int) -> bool:
        if idx == len(masks):
            return True
        m = masks[idx]
        # Check constraints already forced among subsets (a, b) with a|b == m
        for col in (0, 1):
            bad = False
            for a, b in pairs_by_union[m]:
                if colors[a] == col and colors[b] == col:
                    bad = True
                    break
            if not bad:
                colors[m] = col
                if dfs(idx + 1):
                    return True
                colors[m] = -1
        return False

    colors[1] = 0
    return not dfs(1)


def check_gr_sum_n8_unsat() -> bool:
    u_words = []
    for tup in itertools.product(range(3), repeat=3):
        if 1 in tup and 2 in tup and tup.index(1) < tup.index(2):
            u_words.append(tup)
    forbidden = set()
    N = 8
    for b1 in range(1, N - 1):
        for b2 in range(1, N - b1):
            for b3 in range(1, N + 1 - b1 - b2):
                bs = (b1, b2, b3)
                pts = tuple(sorted({
                    sum(bs[idx] for idx, sym in enumerate(u) if sym != 0)
                    for u in u_words
                }))
                forbidden.add(pts)
    for mask in range(1 << 7):
        cols = {s: (mask >> (s - 2)) & 1 for s in range(2, 9)}
        if all(len({cols[p] for p in f}) > 1 for f in forbidden):
            return False
    return True


def verify_cert_03(cert: Dict[str, Any]) -> None:
    verified_ramsey: Dict[Tuple[int, int], int] = {}
    for w in cert["ramsey_graph_witnesses"]:
        s1 = w["s_minus_1"]
        ell = w["ell"]
        r_pal = w["r_pal"]
        if not verify_ramsey_graph_exact(w["edges"], r_pal, s1, ell):
            raise AssertionError(f"Invalid Ramsey graph witness for R({s1}, {ell}) at {r_pal}")
        verified_ramsey[(s1, ell)] = r_pal

    for section in ("offdiag_palette_s4", "offdiag_palette_s5"):
        for entry in cert[section]:
            s = entry["s"]
            n = entry["n"]
            N = entry["N"]
            r_pal = entry["r_pal"]
            ell = entry["ell"]
            if verified_ramsey.get((s - 1, ell)) != r_pal:
                raise AssertionError(f"Unverified Ramsey palette R({s-1}, {ell})={r_pal}")
            if N.bit_length() != entry["N_bitlen"]:
                raise AssertionError(f"N_bitlen mismatch at (s={s}, n={n})")
            c_n2 = int_comb(n, 2)
            lhs = int_comb(N, n) * pow(int_comb(r_pal, ell - 1), n) * pow(ell - 1, c_n2)
            rhs = pow(r_pal, c_n2)
            if not (lhs < rhs):
                raise AssertionError(f"Off-diagonal palette inequality failed for (s={s}, n={n})")

    gw = cert["gr_witnesses"]

    # 1. FU(2,2) = GR(1,2,1,2) = 5
    fu2 = gw["fu2_gr_1212"]
    if fu2["N"] != 4 or fu2["threshold"] != 5 or len(fu2["colors"]) != 15:
        raise AssertionError("Malformed fu2_gr_1212 witness")
    cols_fu2 = [0] + fu2["colors"]
    if any(c not in (0, 1) for c in cols_fu2):
        raise AssertionError("Invalid color in fu2_gr_1212")
    for a in range(1, 16):
        for b in range(a + 1, 16):
            if (a & b) == 0:
                if cols_fu2[a] == cols_fu2[b] == cols_fu2[a | b]:
                    raise AssertionError(f"Monochromatic disjoint pair in FU(2,2) N=4: {(a, b)}")
    if not check_fu2_n5_unsat():
        raise AssertionError("Failed exhaustive UNSAT check for FU(2,2) at N=5")

    # 2. GR(2,2,0,2) = 7
    g2202 = gw["gr_2202"]
    if g2202["N"] != 6 or g2202["threshold"] != 7 or len(g2202["colors"]) != 64:
        raise AssertionError("Malformed gr_2202 witness")
    cols_6 = g2202["colors"]
    if any(c not in (0, 1) for c in cols_6):
        raise AssertionError("Invalid color in gr_2202")
    for A in range(1, 64):
        rem = 63 ^ A
        B = rem
        while B:
            if (A & -A) < (B & -B):
                fixed = 63 ^ (A | B)
                sub = fixed
                while True:
                    pts = (sub, sub | A, sub | B, sub | A | B)
                    if len({cols_6[p] for p in pts}) == 1:
                        raise AssertionError(f"Monochromatic 2-subspace in gr_2202: {pts}")
                    if sub == 0:
                        break
                    sub = (sub - 1) & fixed
            B = (B - 1) & rem

    # 3. GR_sum(1,3,2,2) = 8
    gsum = gw["gr_sum_1322"]
    if gsum["N"] != 7 or gsum["threshold"] != 8:
        raise AssertionError("Malformed gr_sum_1322")
    scols = {int(k): v for k, v in gsum["sum_colors"].items()}
    if set(scols.keys()) != set(range(2, 8)) or any(v not in (0, 1) for v in scols.values()):
        raise AssertionError("Invalid sum_colors domain/range in gr_sum_1322")
    u_words_132 = [
        tup for tup in itertools.product(range(3), repeat=3)
        if 1 in tup and 2 in tup and tup.index(1) < tup.index(2)
    ]
    for b1 in range(1, 6):
        for b2 in range(1, 7 - b1):
            for b3 in range(1, 8 - b1 - b2):
                bs = (b1, b2, b3)
                pts = {sum(bs[idx] for idx, sym in enumerate(u) if sym != 0) for u in u_words_132}
                if len({scols[p] for p in pts}) == 1:
                    raise AssertionError(f"Monochromatic subspace in gr_sum_1322 N=7: {bs}")
    if not check_gr_sum_n8_unsat():
        raise AssertionError("Failed exhaustive UNSAT check for gr_sum_1322 at N=8")

    # 4. Domain-coherence necessity at K=2, m=3, N=15 > 12=2*R(3,3)
    gdom = gw["gr_dom_coherence_necessity"]
    if not (gdom["m"] == 3 and gdom["k"] == 2 and gdom["K"] == 2 and gdom["N"] == 15 > gdom["linear_ramsey_2R33"]):
        raise AssertionError("Invalid gr_dom_coherence_necessity metadata")
    for sizes in itertools.product((1, 2), repeat=3):
        cols_seen = set()
        for u in u_words_132:
            len_a = sum(sizes[idx] for idx, sym in enumerate(u) if sym == 1)
            len_b = sum(sizes[idx] for idx, sym in enumerate(u) if sym == 2)
            cols_seen.add(0 if len_a == len_b else 1)
        if len(cols_seen) != 2:
            raise AssertionError(f"Coherence counterexample failed for block sizes {sizes}")

    # 5. GR_sym(1,3,2,2) >= 71 (N=70 table)
    gs1322 = gw["gr_sym_1322"]
    N70 = gs1322["N"]
    if N70 != 70 or gs1322["lower_bound"] != 71:
        raise AssertionError("Invalid gr_sym_1322 header")
    tab70 = {}
    for row in gs1322["table"]:
        if len(row) != 4 or row[3] not in (0, 1):
            raise AssertionError("Invalid row in gr_sym_1322 table")
        tab70[(row[0], row[1], row[2])] = row[3]
    u_masks_132 = [([idx for idx, s in enumerate(u) if s == 1],
                    [idx for idx, s in enumerate(u) if s == 2]) for u in u_words_132]
    for a1 in range(1, N70):
        for a2 in range(1, N70 + 1 - a1):
            if (N70 - a1 - a2, a1, a2) not in tab70:
                raise AssertionError(f"Missing entry {(N70 - a1 - a2, a1, a2)} in gr_sym_1322")
    for b1 in range(1, N70 - 1):
        for b2 in range(1, N70 - b1):
            for b3 in range(1, N70 + 1 - b1 - b2):
                bs = (b1, b2, b3)
                cols_p = set()
                for p1, p2 in u_masks_132:
                    s1 = sum(bs[i] for i in p1)
                    s2 = sum(bs[j] for j in p2)
                    cols_p.add(tab70[(N70 - s1 - s2, s1, s2)])
                if len(cols_p) == 1:
                    raise AssertionError(f"Monochromatic 3-subspace in gr_sym_1322 N=70: {bs}")

    # 6. GR_sym(2,2,1,2) >= 31 and Rabung 2p witnesses
    gs2212 = gw["gr_sym_2212"]
    checks_221 = [(gs2212["N"], 2, gs2212["table"])]
    for rw in gw["rabung_2p_witnesses"]:
        checks_221.append((rw["N"], rw["r"], rw["table"]))
    for N_val, r_val, table in checks_221:
        tab = {}
        for row in table:
            if len(row) != 4 or not (0 <= row[3] < r_val):
                raise AssertionError(f"Invalid row in (2,2,1,{r_val}) table at N={N_val}")
            tab[(row[0], row[1], row[2])] = row[3]
        for c0 in range(N_val):
            for c1 in range(N_val - c0):
                cs = N_val - c0 - c1
                if (c0, c1, cs) not in tab:
                    raise AssertionError(f"Missing {(c0, c1, cs)} in (2,2,1,{r_val}) table")
        for c0 in range(N_val - 1):
            for c1 in range(N_val - 1 - c0):
                rem = N_val - c0 - c1
                for a1 in range(1, rem):
                    a2 = rem - a1
                    pts = (
                        (c0 + a1, c1, a2),
                        (c0, c1 + a1, a2),
                        (c0 + a2, c1, a1),
                        (c0, c1 + a2, a1),
                        (c0, c1, a1 + a2),
                    )
                    if len({tab[p] for p in pts}) == 1:
                        raise AssertionError(f"Monochromatic 2-subspace in (2,2,1,{r_val}) at N={N_val}: {(c0,c1,a1,a2)}")

    # 7. T_2^(4) <= C([5], 3) isomorphism
    t24 = gw["t2_4_cube_isomorphism"]
    if t24["n_vertices"] != 10 or t24["n_triples"] != 10:
        raise AssertionError("Invalid T_2^(4) counts")
    verts = []
    pairs = []
    triples = []
    for item in t24["bijection"]:
        v = tuple(item["t2_4_vertex"])
        p = tuple(item["pair_in_5"])
        tr = tuple(item["triple_in_5"])
        if len(v) != 4 or any(x < 0 for x in v) or sum(v) != 2:
            raise AssertionError(f"Invalid T_2^(4) vertex: {v}")
        if len(p) != 2 or not (0 <= p[0] < p[1] < 5):
            raise AssertionError(f"Invalid pair_in_5: {p}")
        if set(p) | set(tr) != {0, 1, 2, 3, 4} or len(tr) != 3 or list(tr) != sorted(tr):
            raise AssertionError(f"Invalid complement triple: {tr}")
        verts.append(v)
        pairs.append(p)
        triples.append(tr)
    if len(set(verts)) != 10 or len(set(pairs)) != 10 or len(set(triples)) != 10:
        raise AssertionError("T_2^(4) bijection not injective")
    for i in range(10):
        for j in range(i + 1, 10):
            t_deg = len(set(triples[i]) & set(triples[j]))
            p_deg = len(set(pairs[i]) & set(pairs[j]))
            if (t_deg == 2) != (p_deg == 1):
                raise AssertionError(f"Degree mismatch at ({i}, {j})")


def verify_directory(cert_dir: Path = DEFAULT_CERT_DIR) -> None:
    loaded = verify_manifest(cert_dir)
    verify_cert_01(loaded["CERT_01_chiral_stepping_up.json"])
    verify_cert_02(loaded["CERT_02_multicolor_online_upper.json"])
    verify_cert_03(loaded["CERT_03_offdiag_palette_and_gr_bridge.json"])


def main() -> int:
    cert_dir = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT_CERT_DIR
    verify_directory(cert_dir)
    print(f"ALL_CERTIFICATES_VERIFIED: zero-float stdlib audit passed ({cert_dir})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
