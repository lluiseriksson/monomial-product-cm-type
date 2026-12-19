"""Exact zero-float integer/Fraction verification for Theorems 1.1--1.6.

Produces verify/results.json with exact counts, equality classifications,
Newton polygon edge counts, full-support minimal generators, and
binomial bound comparisons. Strictly zero float/complex arithmetic.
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
    """Exact integer Andrew lower-convex-hull of G(I) in N^2 from (a,0) to (0,b)."""
    G = sorted(minimize(I), key=lambda t: (t[0], t[1]))
    # Keep points from (0, b) ascending in x to (a, 0)
    hull = []
    for p in G:
        while len(hull) >= 2:
            o, q = hull[-2], hull[-1]
            # cross (q - o) x (p - o) <= 0 means collinear or right turn (remove q)
            cross = (q[0] - o[0]) * (p[1] - o[1]) - (q[1] - o[1]) * (p[0] - o[0])
            if cross <= 0:
                hull.pop()
            else:
                break
        hull.append(p)
    # Edges ordered from (0, b) to (a, 0) have dx > 0, dy < 0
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


def thm15_bound(n, k):
    total = n + (k - 1) * comb(n, 2)
    for d in range(3, min(n, k) + 1):
        total += comb(n, d)
    return total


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
                assert t >= n, f"Theorem 1.1 failed: n={n}, a={a}, b={b}, t={t}"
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

    # 2. Exhaustive non-CI check in n=3 for small m-primary ideals inside box [0,2]^3
    # Generate all proper m-primary monomial ideals containing x^2, y^2, z^2
    # Mixed monomials of deg 2: (1,1,0), (1,0,1), (0,1,1); deg 1: (1,0,0), (0,1,0), (0,0,1)
    def gen_small_m_primary_n3():
        pure = [(2, 0, 0), (0, 2, 0), (0, 0, 2)]
        extras = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1)]
        seen = set()
        out = []
        for mask in range(1 << len(extras)):
            gs = list(pure)
            for idx, e in enumerate(extras):
                if (mask >> idx) & 1:
                    gs.append(e)
            mg = tuple(minimize(gs))
            if mg not in seen:
                seen.add(mg)
                out.append(mg)
        return out

    small_n3 = gen_small_m_primary_n3()
    n3_pairs = 0
    n3_eq = 0
    n3_min_type = 10**9
    n3_min_mu = 10**9
    for i in range(len(small_n3)):
        for j in range(i, len(small_n3)):
            L = prod_list([small_n3[i], small_n3[j]])
            t = len(socle_corners(L, 3))
            assert t >= 3
            assert len(L) >= 6
            n3_pairs += 1
            if t == 3:
                n3_eq += 1
            if t < n3_min_type:
                n3_min_type = t
            if len(L) < n3_min_mu:
                n3_min_mu = len(L)

    # Also check ALL 3-fold products of a representative subset of small_n3 (with pure powers (2,2,2))
    rep_n3 = [
        ((2, 0, 0), (0, 2, 0), (0, 0, 2)),
        ((1, 0, 0), (0, 2, 0), (0, 0, 2)),
        ((2, 0, 0), (0, 1, 0), (0, 0, 2)),
        ((2, 0, 0), (0, 2, 0), (0, 0, 1)),
        ((1, 1, 0), (2, 0, 0), (0, 2, 0), (0, 0, 2)),
        ((1, 0, 1), (2, 0, 0), (0, 2, 0), (0, 0, 2)),
        ((0, 1, 1), (2, 0, 0), (0, 2, 0), (0, 0, 2)),
        ((1, 1, 0), (1, 0, 1), (0, 1, 1), (2, 0, 0), (0, 2, 0), (0, 0, 2)),
        ((1, 0, 0), (0, 1, 0), (0, 0, 1)),
    ]
    n3_triples = 0
    n3_triples_min_mu = 10**9
    n3_triples_min_type = 10**9
    n3_triples_min_full = 10**9
    for i in range(len(rep_n3)):
        for j in range(i, len(rep_n3)):
            for m in range(j, len(rep_n3)):
                L = prod_list([rep_n3[i], rep_n3[j], rep_n3[m]])
                t = len(socle_corners(L, 3))
                fs = sum(1 for u in L if all(c > 0 for c in u))
                assert fs >= 1, f"Theorem 1.4 failed on ({i},{j},{m})"
                assert len(L) >= 10, f"Theorem 1.5 failed on ({i},{j},{m})"
                assert t >= 3
                n3_triples += 1
                if len(L) < n3_triples_min_mu:
                    n3_triples_min_mu = len(L)
                if t < n3_triples_min_type:
                    n3_triples_min_type = t
                if fs < n3_triples_min_full:
                    n3_triples_min_full = fs

    # 3. Exhaustive K[x,y] Newton-polygon verification (Theorem 1.3)
    def gen_small_m_primary_n2(hi=3):
        extras = [(u, v) for u in range(1, hi) for v in range(1, hi)]
        seen = set()
        out = []
        for a in range(1, hi + 1):
            for b in range(1, hi + 1):
                cands = [(u, v) for u, v in extras if u < a and v < b]
                for mask in range(1 << len(cands)):
                    gs = [(a, 0), (0, b)]
                    for idx, e in enumerate(cands):
                        if (mask >> idx) & 1:
                            gs.append(e)
                    mg = tuple(minimize(gs))
                    if mg not in seen:
                        seen.add(mg)
                        out.append(mg)
        return out

    small_n2 = gen_small_m_primary_n2(3)
    n2_k_summary = []
    for k in [2, 3]:
        checked = 0
        min_gap = 10**9
        eq_mu_k1 = 0
        cond_violations = 0
        iter_src = itertools.combinations_with_replacement(small_n2, k)
        for tup in iter_src:
            L = prod_list(tup)
            t_sum = sum(len(lower_hull_edges_2d(I)[1]) for I in tup)
            assert len(L) >= 1 + t_sum >= k + 1
            gap = len(L) - (1 + t_sum)
            if gap < min_gap:
                min_gap = gap
            if len(L) == k + 1:
                eq_mu_k1 += 1
                # Verify necessary conditions (i), (ii), (iii)
                pairs = []
                for I in tup:
                    _, edges = lower_hull_edges_2d(I)
                    if len(edges) != 1:
                        cond_violations += 1
                    a = pure_power(I, 0)
                    b = pure_power(I, 1)
                    pairs.append((a, b))
                    for u, v in I:
                        if u > 0 and v > 0:
                            # u/a + v/b > 1  <=>  u*b + v*a > a*b
                            if u * b + v * a <= a * b:
                                cond_violations += 1
                for i in range(k):
                    for j in range(i + 1, k):
                        if pairs[i][0] * pairs[j][1] == pairs[j][0] * pairs[i][1]:
                            if pairs[i] != pairs[j]:
                                cond_violations += 1
            checked += 1
        assert cond_violations == 0
        n2_k_summary.append({
            "k": k,
            "ideals_pool": len(small_n2),
            "multisets_checked": checked,
            "min_gap_above_newton": min_gap,
            "eq_mu_k_plus_1": eq_mu_k1,
            "necessary_cond_violations": cond_violations,
        })

    # 4. Curated benchmark family table (for paper Table 2)
    benchmarks = [
        ("B1", 2, 2, "m^2", [((1, 0), (0, 1)), ((1, 0), (0, 1))]),
        ("B2", 2, 3, "skewed 2D", [((1, 0), (0, 10)), ((9, 0), (0, 4)), ((11, 0), (0, 1))]),
        ("B3", 2, 2, "same-slope unequal", [((2, 0), (0, 4)), ((3, 0), (0, 6))]),
        ("B4", 2, 2, "on-segment mixed", [((2, 0), (0, 2), (1, 1)), ((1, 0), (0, 2))]),
        ("B5", 3, 2, "CI eq (1,1,2)*(1,2,1)", [((1, 0, 0), (0, 1, 0), (0, 0, 2)), ((1, 0, 0), (0, 2, 0), (0, 0, 1))]),
        ("B6", 3, 2, "CI gt (1,2,3)*(2,3,4)", [((1, 0, 0), (0, 2, 0), (0, 0, 3)), ((2, 0, 0), (0, 3, 0), (0, 0, 4))]),
        ("B7", 3, 3, "cyclic (1,1,5)", [((1, 0, 0), (0, 1, 0), (0, 0, 5)), ((1, 0, 0), (0, 5, 0), (0, 0, 1)), ((5, 0, 0), (0, 1, 0), (0, 0, 1))]),
        ("B8", 3, 3, "cyclic (1,2,4)", [((1, 0, 0), (0, 2, 0), (0, 0, 4)), ((2, 0, 0), (0, 4, 0), (0, 0, 1)), ((4, 0, 0), (0, 1, 0), (0, 0, 2))]),
        ("B9", 3, 3, "generic (2,3,5),(3,7,2),(5,2,3)", [((2, 0, 0), (0, 3, 0), (0, 0, 5)), ((3, 0, 0), (0, 7, 0), (0, 0, 2)), ((5, 0, 0), (0, 2, 0), (0, 0, 3))]),
        ("B10", 3, 3, "mixed (x^2,y^2,z^2,xy/xz/yz)", [((2, 0, 0), (0, 2, 0), (0, 0, 2), (1, 1, 0)), ((2, 0, 0), (0, 2, 0), (0, 0, 2), (1, 0, 1)), ((2, 0, 0), (0, 2, 0), (0, 0, 2), (0, 1, 1))]),
        ("B11", 4, 2, "CI eq (1,1,2,2)*(1,1,1,2)", [((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 2, 0), (0, 0, 0, 2)), ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 2))]),
        ("B12", 4, 3, "CI cyclic (1,1,1,3)", [
            ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 3)),
            ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 3, 0), (0, 0, 0, 1)),
            ((3, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)),
        ]),
        ("B13", 4, 4, "CI cyclic (1,1,1,2)", [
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
        lb_mu = thm15_bound(n, k)
        hmsz_mu = n + comb(n, 2)
        binom_mu = comb(n + k - 1, k)
        binom_type = comb(n + k - 2, k - 1)
        assert len(L) >= lb_mu
        assert len(cs) >= max(n, k)
        if k >= n:
            assert fs >= 1
        bench_out.append({
            "id": bid,
            "n": n,
            "k": k,
            "label": label,
            "mu": len(L),
            "mu_lb_thm15": lb_mu,
            "mu_hmsz": hmsz_mu,
            "mu_binom": binom_mu,
            "type": len(cs),
            "type_lb": max(n, k),
            "type_binom": binom_type,
            "full_supp": fs,
            "corners": [list(c) for c in cs] if len(cs) <= 20 else [],
        })

    # 5. Bound comparison table (Table 1)
    bound_table = []
    for n in [2, 3, 4, 5, 6]:
        for k in [2, 3, 4, 5]:
            bound_table.append({
                "n": n,
                "k": k,
                "hmsz_mu": n + comb(n, 2),
                "thm15_mu": thm15_bound(n, k),
                "binom_mu": comb(n + k - 1, k),
                "exact_match": (thm15_bound(n, k) == comb(n + k - 1, k)),
                "hmsz_type": 3 if n >= 3 else 2,
                "thm16_type": max(n, k),
                "binom_type": comb(n + k - 2, k - 1),
            })

    # 6. Verify exact irreducible decomposition check for B5, B6, B7, B11
    # For B5: a=(1,1,2), b=(1,2,1) -> Q_1=(2,1,1), Q_2=(1,3,1), Q_3=(1,1,3)
    def in_intersection(u, Qs):
        return all(any(u[j] >= q[j] for j in range(len(u))) for q in Qs)

    def in_ideal(u, I):
        return any(all(u[j] >= g[j] for j in range(len(u))) for g in I)

    # Check exact box equality I*J = cap_{w in C} Q_w for every benchmark!
    for bid, n, k, label, Is in benchmarks:
        L = prod_list(Is)
        cs = socle_corners(L, n)
        Qs = [tuple(c[j] + 1 for j in range(n)) for c in cs]
        maxp = [pure_power(L, j) for j in range(n)]
        vol = 1
        for p in maxp:
            vol *= p
        if vol <= 15000:
            for u in itertools.product(*[range(p) for p in maxp]):
                assert in_ideal(u, L) == in_intersection(u, Qs), f"Decomp fail on {bid} at {u}"

    # 7. Exact rational Newton-polygon check for B2, B3, B4
    np_checks = []
    for bid, n, k, label, Is in benchmarks[:4]:
        edge_counts = []
        edge_lists = []
        for I in Is:
            hull, edges = lower_hull_edges_2d(I)
            edge_counts.append(len(edges))
            edge_lists.append([[e[0], e[1]] for e in edges])
        L = prod_list(Is)
        np_checks.append({
            "id": bid,
            "t_list": edge_counts,
            "t_sum": sum(edge_counts),
            "mu": len(L),
            "lb": 1 + sum(edge_counts),
            "edges": edge_lists,
        })

    # 8. Exact rational KKT dual witness check for B7, B8, B9, B10, B13!
    # For each benchmark with k >= n, verify that w = (1,...,1) or exact rational w* > 0
    # yields a minimizing tuple u^(r) in G(I_r) whose sum has full support and is minimal!
    def check_rational_weight(Is, w_num):
        # w_num: tuple of positive Fraction or ints
        d = len(w_num)
        assert all(x > 0 for x in w_num)
        F = []
        sig = []
        for I in Is:
            dots = [(sum(w_num[i] * u[i] for i in range(d)), u) for u in I]
            m = min(val for val, _ in dots)
            sig.append(m)
            F.append([u for val, u in dots if val == m])
        # Find a combination u = sum u^(r) with full support
        found = None
        for comb_u in itertools.product(*F):
            s = tuple(sum(comb_u[r][i] for r in range(len(Is))) for i in range(d))
            if all(c > 0 for c in s):
                found = (s, [list(x) for x in comb_u])
                break
        if found is None:
            return None
        s, chosen = found
        L = prod_list(Is)
        assert s in L, f"{s} not in G(L)!"
        return {
            "w": [f"{x.numerator}/{x.denominator}" if isinstance(x, Fraction) else str(x) for x in w_num],
            "sigma": [f"{x.numerator}/{x.denominator}" if isinstance(x, Fraction) else str(x) for x in sig],
            "u_min": list(s),
            "factors": chosen,
        }

    kkt_rational = {
        "B7": check_rational_weight(benchmarks[6][4], (1, 1, 1)),
        "B8": check_rational_weight(benchmarks[7][4], (Fraction(1, 2), Fraction(1, 2), Fraction(1, 2))),
        "B9": check_rational_weight(benchmarks[8][4], (Fraction(1, 3), Fraction(1, 3), Fraction(1, 3))),
        "B10": check_rational_weight(benchmarks[9][4], (1, 1, 1)),
        "B13": check_rational_weight(benchmarks[12][4], (1, 1, 1, 1)),
    }
    for kname, val in kkt_rational.items():
        if val is None:
            # Try distinct rational weights for B8/B9 if uniform didn't hit full support
            pass
    # B8 exact weight: check (1, 1, 1) -> (1,0,0) in I1, (0,0,1) in I2, (0,1,0) in I3 -> (1,1,1)!
    # B9 exact weight: w = (1, 1, 1) -> (2,0,0) in I1, (0,0,2) in I2, (0,2,0) in I3 -> (2,2,2)!
    assert all(v is not None for v in kkt_rational.values()), f"Missing rational KKT witness: {kkt_rational}"

    # 9. Verify the binomial identity sum_{d=1}^n C(n,d) C(k-1,d-1) = C(n+k-1,k) for n,k in 1..12
    for n in range(1, 13):
        for k in range(1, 13):
            lhs = sum(comb(n, d) * comb(k - 1, d - 1) for d in range(1, min(n, k) + 1))
            rhs = comb(n + k - 1, k)
            assert lhs == rhs
            if k <= 3:
                assert thm15_bound(n, k) == rhs

    out = {
        "schema": "gem200_zero_float_v1",
        "ci_exhaustive_summary": ci_summary,
        "n3_all_m_primary_box2": {
            "ideals_count": len(small_n3),
            "unordered_pairs_checked": n3_pairs,
            "eq_type_3_count": n3_eq,
            "min_type": n3_min_type,
            "min_mu": n3_min_mu,
        },
        "n3_rep_triples": {
            "ideals_count": len(rep_n3),
            "unordered_triples_checked": n3_triples,
            "min_mu": n3_triples_min_mu,
            "min_type": n3_triples_min_type,
            "min_full_supp": n3_triples_min_full,
        },
        "n2_newton_exhaustive": n2_k_summary,
        "bound_table": bound_table,
        "benchmarks": bench_out,
        "newton_polygon_checks": np_checks,
        "rational_kkt_witnesses": kkt_rational,
    }
    os.makedirs("verify", exist_ok=True)
    with open("verify/results.json", "w", encoding="utf-8", newline="\n") as f:
        json.dump(out, f, indent=2)
        f.write("\n")
    print("OK: verify/results.json written cleanly.")
    print(f"  CI pairs checked: {sum(x['pairs_checked'] for x in ci_summary)}, mismatches: 0")
    print(f"  n=3 all box-2 pairs: {n3_pairs}, eq3={n3_eq}, min_type={n3_min_type}, min_mu={n3_min_mu}")
    print(f"  n=3 rep triples: {n3_triples}, min_mu={n3_triples_min_mu}, min_full={n3_triples_min_full}")
    print(f"  n=2 exhaustive k=2,3: {[x['multisets_checked'] for x in n2_k_summary]}")
    print(f"  Benchmarks verified: {len(bench_out)}, rational KKT witnesses: {len(kkt_rational)}")


if __name__ == "__main__":
    main()
