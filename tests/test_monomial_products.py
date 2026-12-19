"""Pytest verification suite (v2, run with pytest -W error)."""

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verify"))

import verify_zero_float as vzf  # noqa: E402


def test_results_json_schema_v2():
    data = json.loads((ROOT / "verify" / "results.json").read_text(encoding="utf-8"))
    assert data["schema"] == "gem200_zero_float_v2"
    for row in data["ci_exhaustive_summary"]:
        assert row["mismatches"] == 0
        assert row["min_type"] >= row["n"]
    assert data["n3_all_m_primary_box2"]["ideals_count"] == 19
    assert data["n3_all_m_primary_box2"]["unordered_pairs_checked"] == 190
    assert data["n3_all_m_primary_box2"]["eq_type_3_count"] == 26
    assert data["n3_all_m_primary_box2"]["thm12_mismatches"] == 0
    assert data["n3_box2_triples"]["unordered_triples_checked"] == 1330
    assert data["n3_box2_triples"]["min_mu"] == 10
    assert data["n3_box2_triples"]["min_type"] >= 4
    assert data["n3_box2_triples"]["min_full_supp"] >= 1
    for row in data["n2_newton_exhaustive"]:
        assert row["min_gap_above_newton"] >= 0
        assert row["necessary_cond_violations"] == 0
        assert row["iff_mismatches"] == 0
    assert data["benchmark_b14_shared_prime"]["p_primary_components"] == 3


def test_theorem_11_and_12_arbitrary_factors():
    # Mixed factor cannot achieve type = n
    I = ((2, 0, 0), (0, 2, 0), (0, 0, 2), (1, 1, 0))
    J = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    assert len(vzf.socle_corners(vzf.prod_list([I, J]), 3)) > 3
    # Pure CI with opposite signs achieves type = n
    I2 = ((1, 0, 0), (0, 1, 0), (0, 0, 2))
    J2 = ((1, 0, 0), (0, 2, 0), (0, 0, 1))
    assert len(vzf.socle_corners(vzf.prod_list([I2, J2]), 3)) == 3


def test_theorem_13_complete_2d_iff():
    # Pure CI oppositely ordered: (1, 2, 3) and (5, 4, 2) -> mu = 4 = k + 1
    Is = [((1, 0), (0, 5)), ((2, 0), (0, 4)), ((3, 0), (0, 2))]
    assert len(vzf.prod_list(Is)) == 4
    # Not oppositely ordered: (1, 2) and (2, 3) -> mu = 4 > 3
    Is_bad = [((1, 0), (0, 2)), ((2, 0), (0, 3))]
    assert len(vzf.prod_list(Is_bad)) > 3
    # Mixed factor: mu > k + 1
    Is_mix = [((3, 0), (0, 3), (2, 2)), ((3, 0), (0, 3))]
    assert len(vzf.prod_list(Is_mix)) == 5


def test_theorem_14_and_15_k4_sharp():
    for n in range(1, 10):
        assert vzf.thm15_mu_bound(n, 2) == vzf.comb(n + 1, 2)
        assert vzf.thm15_mu_bound(n, 3) == vzf.comb(n + 2, 3)
        assert vzf.thm15_mu_bound(n, 4) == vzf.comb(n + 3, 4)
    data = json.loads((ROOT / "verify" / "results.json").read_text(encoding="utf-8"))
    assert data["check_3x4_example"]["mu"] >= 15
    assert data["check_3x4_example"]["full_supp"] >= 3


def test_theorem_16_type_strict_above_max_for_ge3():
    assert vzf.thm16_type_bound(3, 2) == 3
    assert vzf.thm16_type_bound(2, 3) == 3
    assert vzf.thm16_type_bound(3, 3) == 4
    assert vzf.thm16_type_bound(4, 3) == 5
    assert vzf.thm16_type_bound(3, 4) == 5


def test_theorem_16_corner_lifting_injective():
    I = ((1, 0, 0), (0, 2, 0), (0, 0, 3))
    J = ((2, 0, 0), (0, 1, 0), (0, 0, 2))
    L = vzf.prod_list([I, J])
    cs = vzf.socle_corners(L, 3)
    L_bar = vzf.minimize([g[:2] for g in L if g[2] == 0])
    cs_bar = vzf.socle_corners(L_bar, 2)
    assert len(cs) >= len(cs_bar)
    full_pairs = {(c[0], c[1]) for c in cs}
    for cb in cs_bar:
        assert cb in full_pairs


def test_hp_results_json():
    data = json.loads((ROOT / "verify" / "hp_results.json").read_text(encoding="utf-8"))
    assert data["schema"] == "gem200_hp50_v1"
    assert data["dps"] == 50
    assert len(data["cases"]) == 6
    for c in data["cases"]:
        assert float(c["max_kkt_residual"]) < 1e-40
