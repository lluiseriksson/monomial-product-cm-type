"""Parse actual cells of Tables 1, 2, 3, and 4 in paper/main.tex and verify exact parity (v2)."""

import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
tex = (ROOT / "paper" / "main.tex").read_text(encoding="utf-8")
res = json.loads((ROOT / "verify" / "results.json").read_text(encoding="utf-8"))
hp = json.loads((ROOT / "verify" / "hp_results.json").read_text(encoding="utf-8"))
audit_lines = [ln.strip() for ln in (ROOT / "lean" / "audit_output.txt").read_text(encoding="utf-8").splitlines() if ln.strip()]


def extract_table_rows(label):
    m = re.search(rf"\\label\{{{re.escape(label)}\}}.*?\\midrule\s*(.*?)\\bottomrule", tex, re.S)
    assert m, f"Table {label} not found"
    body = m.group(1)
    rows = []
    for ln in body.splitlines():
        ln = ln.strip()
        if not ln or ln.startswith("%"):
            continue
        assert ln.endswith(r"\\"), f"Malformed row in {label}: {ln}"
        cells = [c.strip() for c in ln[:-2].split("&")]
        rows.append(cells)
    return rows


# Table 1: Bound comparison
t1 = extract_table_rows("tab:bounds")
exp1 = [r for r in res["bound_table"] if r["n"] in (2, 3, 4, 5) and r["k"] in (2, 3, 4)]
assert len(t1) == len(exp1)
for cells, r in zip(t1, exp1):
    assert int(cells[0]) == r["n"]
    assert int(cells[1]) == r["k"]
    assert int(cells[2]) == r["hmsz_mu"]
    assert int(cells[3]) == r["thm15_mu"]
    assert int(cells[4]) == r["binom_mu"]
    assert (cells[5] == "yes") == r["exact_match"]
    assert int(cells[6]) == r["hmsz_type"]
    assert int(cells[7]) == r["thm16_type"]
    assert int(cells[8]) == r["binom_type"]

# Table 2: Benchmarks
t2 = extract_table_rows("tab:benchmarks")
exp2 = res["benchmarks"]
assert len(t2) == len(exp2)
for cells, b in zip(t2, exp2):
    assert cells[0] == b["id"]
    assert int(cells[1]) == b["n"]
    assert int(cells[2]) == b["k"]
    assert int(cells[4]) == b["mu"]
    assert int(cells[5]) == b["mu_lb_thm15"]
    assert int(cells[6]) == b["type"]
    assert int(cells[7]) == b["type_lb"]
    assert int(cells[8]) == b["full_supp"]

# Table 3: 50-digit mpmath KKT checks
t3 = extract_table_rows("tab:hp")
exp3 = hp["cases"]
assert len(t3) == len(exp3)
for cells, c in zip(t3, exp3):
    assert cells[0].replace(r"\_", "_") == c["name"]
    assert int(cells[1]) == c["d"]
    assert int(cells[2]) == c["k"]
    assert cells[3] == c["phi_star"]
    assert cells[4] == c["max_kkt_residual"]
    assert cells[5] == c["coercive_far_value"]

# Table 4: Lean 4.36.0 exact declaration & axiom parity (33 declarations)
m4 = re.search(r"\\label\{tab:lean\}.*?\\endfoot\s*(.*?)\\end\{longtable\}", tex, re.S)
assert m4, "Table tab:lean not found"
t4 = []
for ln in m4.group(1).splitlines():
    ln = ln.strip()
    if not ln:
        continue
    assert ln.endswith(r"\\"), f"Malformed row in tab:lean: {ln}"
    cells = [c.strip() for c in ln[:-2].split("&")]
    t4.append(cells)
assert len(t4) == len(audit_lines) == 33, f"Table 4 count {len(t4)} != {len(audit_lines)}"
for cells, ln in zip(t4, audit_lines):
    rest = ln[len("'MonomialProductCMType."):]
    name, tail = rest.split("'", 1)
    ax_str = "none" if "does not depend on any axioms" in tail else tail.split("[", 1)[1].rstrip("]")
    assert cells[0] == r"\texttt{" + name.replace("_", r"\_") + "}"
    assert cells[1] == r"\texttt{" + ax_str + "}"

# Benchmark definitions longtable parity (14 rows: B1..B14)
mb = re.search(r"\\label\{tab:bdefs\}.*?\\endfoot\s*(.*?)\\end\{longtable\}", tex, re.S)
assert mb, "Table tab:bdefs not found"
tb = [ln.strip() for ln in mb.group(1).splitlines() if ln.strip()]
assert len(tb) == 14

assert "Lluís" not in tex and r"Llu\'is" not in tex
for bad in ["—", "–", "--"]:
    assert bad not in tex, f"Forbidden dash '{bad}' in main.tex"
assert tex.count(r"\documentclass") == 1
assert r"\Soc(S/L) \cong \operatorname{Ext}_S^n" not in tex
assert r"\Soc(S/L) \cong \Ext_S^n" not in tex

print(f"OK: check_tex_parity.py passed (T1={len(t1)}, T2={len(t2)}, T3={len(t3)}, T4={len(t4)}, BDEFS={len(tb)}).")
