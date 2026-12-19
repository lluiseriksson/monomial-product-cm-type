"""Exact zero-float integer and Fraction verification for Theorems 1.1 through 1.6.

Strictly zero float, complex, or bare division operations (enforced by verify/ast_audit.py).
Outputs verify/results.json with complete explicit benchmark definitions and exhaustive censuses.
"""

from __future__ import annotations

import itertools
import json
import os
from fractions import Fraction


def minimize(gens):
    gs = sorted(set(gens), key=lambda t: (sum(t), t))
    out = []
    for g in gs:
        if not any(all(h[i] <= g[i] for i in range(len(g))) for h in out):
            out.append(g)
    return out


def prod_ideals(J, L):
    n = len(J[0])
    return minimize(tuple(a[i] + b[i] for i in range(n)) for a in J for b in L)


def prod_list(Is):
    P = minimize(Is[0])
    for I in Is[1:]:
        P = prod_ideals(P, minimize(I))
    return P


def pure_power(I, i):
    n = len(I[0])
    vals = [g[i] for g in I if all(g[j] == 0 for j in range(n) if j != i)]
    if not vals:
        raise ValueError(f"Ideal is not m-primary on coordinate {i}")
    return min(vals)


def is_pure_ci(I):
    G = minimize(I)
    n = len(G[0])
    if len(G) != n:
        return False
    return all(sum(1 for c in g if c > 0) == 1 for g in G)


def socle_corners(I, n):
    I = minimize(I)
    if n == 1:
        return [(pure_power(I, 0) - 1,)]
    if n == 2:
        G = sorted(I, key=lambda t: (-t[0], t[1]))
        return [(G[s][0] - 1, G[s + 1][1] - 1) for s in range(len(G) - 1)]
    maxp = [pure_power(I, i) for i in range(n)]
    vol = 1
    for p in maxp:
        vol *= p
    if vol > 400000:
        raise ValueError(f"Box volume {vol} exceeds cap")
    strides = [1] * n
    for i in range(n - 2, -1, -1):
        strides[i] = strides[i + 1] * maxp[i + 1]
    in_I = bytearray(vol)
    for g in I:
        if any(g[i] >= maxp[i] for i in range(n)):
            continue
        for u in itertools.product(*[range(g[i], maxp[i]) for i in range(n)]):
            idx = 0
            for i in range(n):
                idx += u[i] * strides[i]
            in_I[idx] = 1
    corners = []
    for idx in range(vol):
        if in_I[idx]:
            continue
        ok = True
        rem = idx
        coords = [0] * n
        for i in range(n):
            c = rem // strides[i]
            rem %= strides[i]
            coords[i] = c
            if c + 1 < maxp[i] and not in_I[idx + strides[i]]:
                ok = False
                break
        if ok:
            corners.append(tuple(coords))
    return sorted(corners)


def lower_hull_edges_2d(I):
    """Exact integer Andrew lower-convex-hull of log G(I) from (0, b) to (a, 0)."""
    G = sorted(minimize(I), key=lambda t: (t[0], t[1]))
    hull = []
    for p in G:
        while len(hull) >= 2:
            o, q = hull[-2], hull[-1]
            cross = (q[0] - o[0]) * (p[1] - o[1]) - (q[1] - o[1]) * (p[0] - o[0])
            if cross <= 0:
                hull.pop()
            else:
                break
        hull.append(p)
    edges = []
    for s in range(len(hull) - 1):
        p, q = hull[s], hull[s + 1]
        edges.append((q[0] - p[0], q[1] - p[1]))
    return hull, edges


def comb(n, k):
    if k < 0 or k > n:
        return 0
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= n - i + 1
        den *= i
    return num // den


def thm15_mu_bound(n, k):
    """Upgraded Theorem 1.5 bound using >= d full-support generators for k > d."""
    if k == 1:
        return n
    total = n + (k - 1) * comb(n, 2)
    for d in range(3, min(n, k - 1) + 1):
        total += d * comb(n, d)
    if 3 <= k <= n:
        total += comb(n, k)
    return total


def thm16_type_bound(n, k):
    """Upgraded Theorem 1.6(a) bound: max(n, k) + 1 for n, k >= 3."""
    if n >= 3 and k >= 3:
        return max(n, k) + 1
    return max(n, k)


def in_intersection(u, Qs):
    return all(any(u[j] >= q[j] for j in range(len(u))) for q in Qs)


def in_ideal(u, I):
    return any(all(u[j] >= g[j] for j in range(len(u))) for g in I)


def main():
    # 1. Theorem 1.1 & 1.2: Exhaustive complete-intersection scan
    ci_summary = []
    for n, hi in [(2, 5), (3, 3), (4, 2)]:
        total = 0
        eq_count = 0
        gt_count = 0
        min_type = 10**9
        max_type = 0
        mismatches = 0
        for a in itertools.product(range(1, hi + 1), repeat=n):
            for b in itertools.product(range(1, hi + 1), repeat=n):
                if a > b:
                    continue
                total += 1
                I = [tuple(a[i] if j == i else 0 for j in range(n)) for i in range(n)]
                J = [tuple(b[i] if j == i else 0 for j in range(n)) for i in range(n)]
                L = prod_list([I, J])
                t = len(socle_corners(L, n))
                assert t >= n
                lt = sum(1 for i in range(n) if a[i] < b[i])
                gt = sum(1 for i in range(n) if a[i] > b[i])
                pred_eq = (lt <= 1 and gt <= 1)
                if (t == n) != pred_eq:
                    mismatches += 1
                if t == n:
                    eq_count += 1
                else:
                    gt_count += 1
                if t < min_type:
                    min_type = t
                if t > max_type:
                    max_type = t
        assert mismatches == 0
        ci_summary.append({
            "n": n,
            "hi": hi,
            "pairs_checked": total,
            "eq_count": eq_count,
            "gt_count": gt_count,
            "min_type": min_type,
            "max_type": max_type,
            "mismatches": mismatches,
        })

    # 2. COMPLETE exhaustive 3-variable square-box enumeration INCLUDING (1, 1, 1) -> 19 ideals, 190 pairs, 1330 triples!
    pure3 = [(2, 0, 0), (0, 2, 0), (0, 0, 2)]
    extras3 = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1), (1, 1, 1)]
    seen3 = set()
    box2_n3 = []
    for mask in range(1 << len(extras3)):
        gs = list(pure3) + [extras3[idx] for idx in range(len(extras3)) if (mask >> idx) & 1]
        mg = tuple(minimize(gs))
        if mg not in seen3:
            seen3.add(mg)
            box2_n3.append(mg)
    assert len(box2_n3) == 19, f"Expected 19 proper ideals containing (x^2,y^2,z^2), got {len(box2_n3)}"

    n3_pairs = 0
    n3_eq = 0
    n3_min_type = 10**9
    n3_min_mu = 10**9
    n3_thm12_mismatches = 0
    for i in range(len(box2_n3)):
        for j in range(i, len(box2_n3)):
            I, J = box2_n3[i], box2_n3[j]
            L = prod_list([I, J])
            t = len(socle_corners(L, 3))
            assert t >= 3
            assert len(L) >= 6
            # Verify upgraded Theorem 1.2 (for ALL monomial factors, not just CI!)
            a = [pure_power(I, c) for c in range(3)]
            b = [pure_power(J, c) for c in range(3)]
            pred = (
                is_pure_ci(I)
                and is_pure_ci(J)
                and sum(1 for c in range(3) if a[c] < b[c]) <= 1
                and sum(1 for c in range(3) if a[c] > b[c]) <= 1
            )
            if (t == 3) != pred:
                n3_thm12_mismatches += 1
            n3_pairs += 1
            if t == 3:
                n3_eq += 1
            if t < n3_min_type:
                n3_min_type = t
            if len(L) < n3_min_mu:
                n3_min_mu = len(L)
    assert n3_pairs == 190
    assert n3_thm12_mismatches == 0

    # All 1330 unordered triples from the full 19-ideal 3-variable square-box family!
    n3_triples = 0
    n3_triples_min_mu = 10**9
    n3_triples_min_type = 10**9
    n3_triples_min_full = 10**9
    for tup in itertools.combinations_with_replacement(box2_n3, 3):
        L = prod_list(tup)
        t = len(socle_corners(L, 3))
        fs = sum(1 for u in L if all(c > 0 for c in u))
        assert fs >= 1
        assert len(L) >= 10
        assert t >= 4  # Upgraded Theorem 1.6(a): max(3,3) + 1 = 4!
        n3_triples += 1
        if len(L) < n3_triples_min_mu:
            n3_triples_min_mu = len(L)
        if t < n3_triples_min_type:
            n3_triples_min_type = t
        if fs < n3_triples_min_full:
            n3_triples_min_full = fs
    assert n3_triples == 1330

    # 3. Exhaustive K[x,y] Newton-polygon & upgraded Theorem 1.3(c) verification (k=2, 3)
    def gen_small_m_primary_n2(hi=3):
        extras = [(u, v) for u in range(1, hi) for v in range(1, hi)]
        seen = set()
        out = []
        for a in range(1, hi + 1):
            for b in range(1, hi + 1):
                cands = [(u, v) for u, v in extras if u < a and v < b]
                for mask in range(1 << len(cands)):
                    gs = [(a, 0), (0, b)] + [cands[idx] for idx in range(len(cands)) if (mask >> idx) & 1]
                    mg = tuple(minimize(gs))
                    if mg not in seen:
                        seen.add(mg)
                        out.append(mg)
        return out

    small_n2 = gen_small_m_primary_n2(3)
    assert len(small_n2) == 19
    n2_k_summary = []
    for k in [2, 3]:
        checked = 0
        min_gap = 10**9
        eq_mu_k1 = 0
        cond_violations = 0
        iff_mismatches = 0
        for tup in itertools.combinations_with_replacement(small_n2, k):
            L = prod_list(tup)
            t_sum = sum(len(lower_hull_edges_2d(I)[1]) for I in tup)
            assert len(L) >= 1 + t_sum >= k + 1
            gap = len(L) - (1 + t_sum)
            if gap < min_gap:
                min_gap = gap
            # Upgraded Theorem 1.3(c): mu == k+1 iff all pure CI and oppositely sortable
            all_ci = all(is_pure_ci(I) for I in tup)
            if all_ci:
                ab = sorted([(pure_power(I, 0), pure_power(I, 1)) for I in tup], key=lambda p: (p[0], -p[1]))
                opp_sorted = all(ab[i][1] >= ab[i + 1][1] for i in range(k - 1))
                pred_eq = opp_sorted
            else:
                pred_eq = False
            if (len(L) == k + 1) != pred_eq:
                iff_mismatches += 1
            if len(L) == k + 1:
                eq_mu_k1 += 1
                pairs = []
                for I in tup:
                    _, edges = lower_hull_edges_2d(I)
                    if len(edges) != 1:
                        cond_violations += 1
                    a = pure_power(I, 0)
                    b = pure_power(I, 1)
                    pairs.append((a, b))
                    for u, v in I:
                        if u > 0 and v > 0 and u * b + v * a <= a * b:
                            cond_violations += 1
                for i in range(k):
                    for j in range(i + 1, k):
                        if pairs[i][0] * pairs[j][1] == pairs[j][0] * pairs[i][1] and pairs[i] != pairs[j]:
                            cond_violations += 1
            checked += 1
        assert cond_violations == 0
        assert iff_mismatches == 0
        n2_k_summary.append({
            "k": k,
            "ideals_pool": len(small_n2),
            "multisets_checked": checked,
            "min_gap_above_newton": min_gap,
            "eq_mu_k_plus_1": eq_mu_k1,
            "necessary_cond_violations": cond_violations,
            "iff_mismatches": iff_mismatches,
        })

    # 4. Curated benchmark family table B1..B14 (explicit factor lists stored!)
    # B14 tests Theorem 1.6(b): shared minimal prime p = (x_1, x_2, x_3) of height 3 in K[x_1,x_2,x_3,x_4]!
    benchmarks = [
        ("B1", 2, 2, "maximal square", [((1, 0), (0, 1)), ((1, 0), (0, 1))]),
        ("B2", 2, 3, "skewed 2D triple", [((1, 0), (0, 10)), ((9, 0), (0, 4)), ((11, 0), (0, 1))]),
        ("B3", 2, 2, "same-slope unequal", [((2, 0), (0, 4)), ((3, 0), (0, 6))]),
        ("B4", 2, 2, "on-segment mixed", [((2, 0), (0, 2), (1, 1)), ((1, 0), (0, 2))]),
        ("B5", 3, 2, "CI eq (1,1,2),(1,2,1)", [((1, 0, 0), (0, 1, 0), (0, 0, 2)), ((1, 0, 0), (0, 2, 0), (0, 0, 1))]),
        ("B6", 3, 2, "CI gt (1,2,3),(2,3,4)", [((1, 0, 0), (0, 2, 0), (0, 0, 3)), ((2, 0, 0), (0, 3, 0), (0, 0, 4))]),
        ("B7", 3, 3, "cyclic (1,1,5)", [((1, 0, 0), (0, 1, 0), (0, 0, 5)), ((1, 0, 0), (0, 5, 0), (0, 0, 1)), ((5, 0, 0), (0, 1, 0), (0, 0, 1))]),
        ("B8", 3, 3, "cyclic (1,2,4)", [((1, 0, 0), (0, 2, 0), (0, 0, 4)), ((2, 0, 0), (0, 4, 0), (0, 0, 1)), ((4, 0, 0), (0, 1, 0), (0, 0, 2))]),
        ("B9", 3, 3, "generic (2,3,5) perm", [((2, 0, 0), (0, 3, 0), (0, 0, 5)), ((3, 0, 0), (0, 7, 0), (0, 0, 2)), ((5, 0, 0), (0, 2, 0), (0, 0, 3))]),
        ("B10", 3, 3, "mixed xy, xz, yz", [((2, 0, 0), (0, 2, 0), (0, 0, 2), (1, 1, 0)), ((2, 0, 0), (0, 2, 0), (0, 0, 2), (1, 0, 1)), ((2, 0, 0), (0, 2, 0), (0, 0, 2), (0, 1, 1))]),
        ("B11", 4, 2, "CI eq (1,1,2,2),(1,1,1,2)", [((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 2, 0), (0, 0, 0, 2)), ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 2))]),
        ("B12", 4, 3, "CI cyclic (1,1,1,3)", [
            ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 3)),
            ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 3, 0), (0, 0, 0, 1)),
            ((3, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)),
        ]),
        ("B13", 4, 4, "CI cyclic (2,1,1,1)", [
            ((2, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)),
            ((1, 0, 0, 0), (0, 2, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)),
            ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 2, 0), (0, 0, 0, 1)),
            ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 2)),
        ]),
    ]
    bench_out = []
    for bid, n, k, label, Is in benchmarks:
        L = prod_list(Is)
        cs = socle_corners(L, n)
        fs = sum(1 for u in L if all(c > 0 for c in u))
        lb_mu = thm15_mu_bound(n, k)
        lb_type = thm16_type_bound(n, k)
        assert len(L) >= lb_mu
        assert len(cs) >= lb_type
        if k > n:
            assert fs >= n
        elif k == n:
            assert fs >= 1
        # Exact box equality check whenever box volume <= 15000
        Qs = [tuple(c[j] + 1 for j in range(n)) for c in cs]
        maxp = [pure_power(L, j) for j in range(n)]
        vol = 1
        for p in maxp:
            vol *= p
        box_checked = False
        if vol <= 15000:
            for u in itertools.product(*[range(p) for p in maxp]):
                assert in_ideal(u, L) == in_intersection(u, Qs), f"Decomp fail on {bid} at {u}"
            box_checked = True
        bench_out.append({
            "id": bid,
            "n": n,
            "k": k,
            "label": label,
            "factors": [[list(g) for g in I] for I in Is],
            "mu": len(L),
            "mu_lb_thm15": lb_mu,
            "mu_hmsz": n + comb(n, 2),
            "mu_binom": comb(n + k - 1, k),
            "type": len(cs),
            "type_lb": lb_type,
            "type_binom": comb(n + k - 2, k - 1),
            "full_supp": fs,
            "box_checked": box_checked,
        })

    # B14: Shared minimal prime p = (x_1, x_2, x_3) of height h = 3 in K[x_1, x_2, x_3, x_4]
    # I = (x_1, x_2, x_3^2 x_4), J = (x_1, x_2^2 x_4, x_3)
    # Dehomogenize x_4 -> 1: I' = (x_1, x_2, x_3^2), J' = (x_1, x_2^2, x_3) in K[x_1,x_2,x_3]
    I14 = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 2, 1))
    J14 = ((1, 0, 0, 0), (0, 2, 0, 1), (0, 0, 1, 0))
    L14 = prod_list([I14, J14])
    I14_p = minimize([g[:3] for g in I14])
    J14_p = minimize([g[:3] for g in J14])
    L14_p = prod_list([I14_p, J14_p])
    cs14_p = socle_corners(L14_p, 3)
    assert len(cs14_p) == 3
    b14_info = {
        "id": "B14",
        "n": 4,
        "h": 3,
        "prime": "(x_1, x_2, x_3)",
        "I": [list(g) for g in I14],
        "J": [list(g) for g in J14],
        "IJ": [list(g) for g in L14],
        "I_prime": [list(g) for g in I14_p],
        "J_prime": [list(g) for g in J14_p],
        "p_primary_components": len(cs14_p),
        "p_primary_corners": [list(c) for c in cs14_p],
    }

    # 5. Bound comparison table (Table 1)
    bound_table = []
    for n in [2, 3, 4, 5, 6]:
        for k in [2, 3, 4, 5]:
            mu_lb = thm15_mu_bound(n, k)
            b_mu = comb(n + k - 1, k)
            bound_table.append({
                "n": n,
                "k": k,
                "hmsz_mu": n + comb(n, 2),
                "thm15_mu": mu_lb,
                "binom_mu": b_mu,
                "exact_match": (mu_lb == b_mu),
                "hmsz_type": 3 if n >= 3 else 2,
                "thm16_type": thm16_type_bound(n, k),
                "binom_type": comb(n + k - 2, k - 1),
            })

    # 6. Check exact all-ones rational witness for B7, B8, B9, B10, B13
    def check_rational_weight(Is, w_num):
        d = len(w_num)
        assert all(x > 0 for x in w_num)
        F = []
        sig = []
        for I in Is:
            dots = [(sum(w_num[i] * u[i] for i in range(d)), u) for u in I]
            m = min(val for val, _ in dots)
            sig.append(m)
            F.append([u for val, u in dots if val == m])
        found = None
        for comb_u in itertools.product(*F):
            s = tuple(sum(comb_u[r][i] for r in range(len(Is))) for i in range(d))
            if all(c > 0 for c in s):
                found = (s, [list(x) for x in comb_u])
                break
        assert found is not None
        s, chosen = found
        L = prod_list(Is)
        assert s in L
        return {
            "w": [str(x) for x in w_num],
            "sigma": [str(x) for x in sig],
            "u_min": list(s),
            "factors": chosen,
        }

    kkt_rational = {
        "B7": check_rational_weight(benchmarks[6][4], (1, 1, 1)),
        "B8": check_rational_weight(benchmarks[7][4], (1, 1, 1)),
        "B9": check_rational_weight(benchmarks[8][4], (1, 1, 1)),
        "B10": check_rational_weight(benchmarks[9][4], (1, 1, 1)),
        "B13": check_rational_weight(benchmarks[12][4], (1, 1, 1, 1)),
    }

    # 7. Exact binomial identity check for k = 4 (all n in 1..12)
    for n in range(1, 13):
        assert thm15_mu_bound(n, 4) == comb(n + 3, 4)

    # 8. Extra sharpness check: n=3, k=4 full-support >= 3 and mu >= 15 on B14_3x4? Test cyclic (1,1,2) x 4!
    Is_3x4 = [
        ((1, 0, 0), (0, 1, 0), (0, 0, 2)),
        ((1, 0, 0), (0, 2, 0), (0, 0, 1)),
        ((2, 0, 0), (0, 1, 0), (0, 0, 1)),
        ((1, 0, 0), (0, 1, 0), (0, 0, 1)),
    ]
    L_3x4 = prod_list(Is_3x4)
    fs_3x4 = sum(1 for u in L_3x4 if all(c > 0 for c in u))
    assert fs_3x4 >= 3
    assert len(L_3x4) >= 15

    out = {
        "schema": "gem200_zero_float_v2",
        "ci_exhaustive_summary": ci_summary,
        "n3_all_m_primary_box2": {
            "ideals_count": len(box2_n3),
            "unordered_pairs_checked": n3_pairs,
            "eq_type_3_count": n3_eq,
            "min_type": n3_min_type,
            "min_mu": n3_min_mu,
            "thm12_mismatches": n3_thm12_mismatches,
        },
        "n3_box2_triples": {
            "ideals_count": len(box2_n3),
            "unordered_triples_checked": n3_triples,
            "min_mu": n3_triples_min_mu,
            "min_type": n3_triples_min_type,
            "min_full_supp": n3_triples_min_full,
        },
        "n2_newton_exhaustive": n2_k_summary,
        "bound_table": bound_table,
        "benchmarks": bench_out,
        "benchmark_b14_shared_prime": b14_info,
        "rational_kkt_witnesses": kkt_rational,
        "check_3x4_example": {
            "mu": len(L_3x4),
            "mu_lb": thm15_mu_bound(3, 4),
            "full_supp": fs_3x4,
            "full_supp_lb": 3,
        },
    }
    os.makedirs("verify", exist_ok=True)
    with open("verify/results.json", "w", encoding="utf-8", newline="\n") as f:
        json.dump(out, f, indent=2)
        f.write("\n")
    print("OK: verify/results.json (v2) written cleanly.")
    print(f"  CI pairs: {sum(x['pairs_checked'] for x in ci_summary)}, mismatches: 0")
    print(f"  n=3 box-2: {len(box2_n3)} ideals, {n3_pairs} pairs (eq3={n3_eq}, mm={n3_thm12_mismatches}), {n3_triples} triples (min_mu={n3_triples_min_mu}, min_type={n3_triples_min_type}, min_fs={n3_triples_min_full})")
    print(f"  n=2 Newton: {[(x['k'], x['multisets_checked'], x['eq_mu_k_plus_1'], x['iff_mismatches']) for x in n2_k_summary]}")
    print(f"  Benchmarks: B1..B13 + B14 (h=3 shared prime, {b14_info['p_primary_components']} p-primary components)")


if __name__ == "__main__":
    main()
