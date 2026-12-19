"""Pytest verification suite (run with pytest -W error)."""

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verify"))

import verify_zero_float as vzf  # noqa: E402


def test_results_json_schema():
    data = json.loads((ROOT / "verify" / "results.json").read_text(encoding="utf-8"))
    assert data["schema"] == "gem200_zero_float_v1"
    for row in data["ci_exhaustive_summary"]:
        assert row["mismatches"] == 0
        assert row["min_type"] >= row["n"]
    for row in data["n2_newton_exhaustive"]:
        assert row["min_gap_above_newton"] >= 0
        assert row["necessary_cond_violations"] == 0
    assert data["n3_all_m_primary_box2"]["min_type"] >= 3
    assert data["n3_all_m_primary_box2"]["min_mu"] >= 6
    assert data["n3_rep_triples"]["min_mu"] >= 10
    assert data["n3_rep_triples"]["min_full_supp"] >= 1


def test_theorem_11_sharp_equality_m2():
    for n in range(1, 7):
        m = [tuple(1 if j == i else 0 for j in range(n)) for i in range(n)]
        L = vzf.prod_list([m, m])
        if n <= 4:
            cs = vzf.socle_corners(L, n)
            assert len(cs) == n
        assert len(L) == n + vzf.comb(n, 2)


def test_theorem_12_complete_intersection_iff():
    # Exact equality cases
    cases_eq = [
        ((1, 2, 3), (1, 2, 3)),
        ((1, 1, 2), (1, 2, 1)),
        ((1, 1, 1, 2), (1, 1, 1, 5)),
        ((2, 3, 1, 4), (2, 1, 3, 4)),
    ]
    for a, b in cases_eq:
        n = len(a)
        I = [tuple(a[i] if j == i else 0 for j in range(n)) for i in range(n)]
        J = [tuple(b[i] if j == i else 0 for j in range(n)) for i in range(n)]
        cs = vzf.socle_corners(vzf.prod_list([I, J]), n)
        assert len(cs) == n

    # Strict inequality cases
    cases_gt = [
        ((1, 1, 1), (2, 2, 1)),
        ((1, 2, 3), (2, 3, 4)),
        ((1, 2, 3, 4), (2, 3, 1, 2)),
    ]
    for a, b in cases_gt:
        n = len(a)
        I = [tuple(a[i] if j == i else 0 for j in range(n)) for i in range(n)]
        J = [tuple(b[i] if j == i else 0 for j in range(n)) for i in range(n)]
        cs = vzf.socle_corners(vzf.prod_list([I, J]), n)
        assert len(cs) > n


def test_theorem_13_newton_polygon_2d():
    # Multi-edge ideal: (x^5, x^2 y, x y^2, y^5) has 3 lower hull edges!
    I = vzf.minimize([(5, 0), (2, 1), (1, 2), (0, 5)])
    _, edges = vzf.lower_hull_edges_2d(I)
    assert len(edges) == 3
    L = vzf.prod_list([I, I])
    assert len(L) >= 1 + 2 * 3
    # Same slope unequal pair
    I1 = [(2, 0), (0, 4)]
    I2 = [(3, 0), (0, 6)]
    assert len(vzf.prod_list([I1, I2])) == 4
    # Same slope equal pair
    assert len(vzf.prod_list([I1, I1])) == 3


def test_theorem_14_full_support_and_15_k3_exact():
    for n in range(1, 10):
        assert vzf.thm15_bound(n, 2) == vzf.comb(n + 1, 2)
        assert vzf.thm15_bound(n, 3) == vzf.comb(n + 2, 3)
    # Verify non-trivial 4D k=4 full support
    Is4 = [
        tuple(tuple(2 if (i == r and j == i) else (1 if j == i else 0) for j in range(4)) for i in range(4))
        for r in range(4)
    ]
    L4 = vzf.prod_list(Is4)
    assert any(all(c > 0 for c in u) for u in L4)
    assert len(L4) >= vzf.thm15_bound(4, 4)


def test_theorem_16_corner_lifting_injective():
    I = ((1, 0, 0), (0, 2, 0), (0, 0, 3))
    J = ((2, 0, 0), (0, 1, 0), (0, 0, 2))
    L = vzf.prod_list([I, J])
    cs = vzf.socle_corners(L, 3)
    # Projection x_2 = 0
    L_bar = vzf.minimize([g[:2] for g in L if g[2] == 0])
    cs_bar = vzf.socle_corners(L_bar, 2)
    assert len(cs) >= len(cs_bar)
    # Every projected corner must lift to a full corner with the same first 2 coordinates
    full_pairs = {(c[0], c[1]) for c in cs}
    for cb in cs_bar:
        assert cb in full_pairs


def test_hp_results_json():
    data = json.loads((ROOT / "verify" / "hp_results.json").read_text(encoding="utf-8"))
    assert data["schema"] == "gem200_hp50_v1"
    assert data["dps"] == 50
    assert len(data["cases"]) == 6
    for c in data["cases"]:
        # Verify residual is 0 or < 1e-40
        assert float(c["max_kkt_residual"]) < 1e-40
