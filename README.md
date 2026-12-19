# Sharp Lower Bounds and Equality Rigidity for the Cohen-Macaulay Type and Generator Counts of Products of Monomial Ideals

Author: Lluis Eriksson
License: MIT

Complete, unconditional, characteristic-free resolution of the maximal-height monomial case of Huneke's question cited in Herzog, Mohammadi Saem, and Zamani (arXiv:1707.07302v3; *Int. J. Algebra Comput.* 29(5), 2019, 827-847, Section 5), together with equality rigidity and sharp `k`-fold extensions across all dimensions:

- **Theorem 1.1:** `type(S / IJ) >= n` for all `n >= 1` and all proper height-`n` monomial ideals `I, J` in `K[x_1,...,x_n]` (sharp, attained by `I = J = m`), plus exact structural constraints on every irredundant irreducible monomial decomposition at equality.
- **Theorem 1.2:** Complete if-and-only-if equality classification for *arbitrary* proper height-`n` monomial factors `I, J`: `type(S / IJ) = n` iff both are pure-power complete intersections with `|{i : a_i < b_i}| <= 1` and `|{i : a_i > b_i}| <= 1` (with canonical decomposition explicitly stated).
- **Theorem 1.3:** Sharp `k`-fold Newton-polygon bound in `K[x,y]`: `mu(I_1...I_k) >= 1 + sum_r t(I_r) >= k + 1` and `type = mu - 1 >= sum_r t(I_r) >= k`, necessary equality conditions (i)-(iii), and complete if-and-only-if equality characterization (all factors pure-power CI with oppositely sortable exponent pairs).
- **Theorem 1.4:** Full-support minimal generators for all `k >= d >= 1` (`>= 1` for `k = d` and `>= d` for `k > d`) via coercive log-tropical optimization, strict hyperplane separation, variance-based strict convexity, and factor-deleted Hall matching.
- **Theorem 1.5:** All-`(n,k)` minimal generator bound matching `C(n+k-1, k)` whenever `n <= 2` (all `k`) or `k <= 4` (all `n`).
- **Theorem 1.6:** (a) Socle-corner lifting giving `type(S / I_1...I_k) >= max(n, k)` for `min(n, k) = 2` and `>= max(n, k) + 1` for `n, k >= 3`; (b) arbitrary-height shared-minimal-prime localization extension via `S_p = F[x_i : i in A]_{p_A F[x_i : i in A]}` with `F = K(x_j : j notin A)`.

## Verification Layers

- `paper/main.tex` and `paper/main.pdf`: Analytical proofs and explicit verification scope (15 pages, 0 LaTeX warnings/overfull/underfull).
- `verify/verify_zero_float.py` + `verify/ast_audit.py`: Exact integer arithmetic checks across 839 CI pairs, 19 proper `m`-primary ideals in `K[x_1,x_2,x_3]` containing `(x_1^2,x_2^2,x_3^2)` (190 pairs, 1,330 triples), `n = 2` Newton exhaustions (190 pairs, 1,330 triples), and benchmarks B1-B14; AST counts `(float literals, float/complex calls, float imports, bare '/' divisions) = (0, 0, 0, 0)`. (Note: JSON key `rational_kkt_witnesses` stores positive-weight minimality witnesses; balanced KKT convex combinations are checked separately in `verify/hp_check.py`.)
- `verify/hp_check.py`: 50-digit `mpmath` KKT balance residual checks on 6 test families (all `0.0`).
- `verify/check_tex_parity.py`: Parses table cells of the generated manuscript tables against verified JSON and Lean audit outputs.
- `tests/test_monomial_products.py`: 7 `pytest -W error` tests.
- `lean/MonomialProductCMType.lean`: Pure-`Init` Lean 4.36.0 auxiliary formalization (`autoImplicit = false`, `warningAsError = true`, 0 `sorry`, 0 `native_decide`) of 33 audited declarations (23 universal combinatorial/arithmetic implications + 10 zero-axiom kernel `decide` certificates; note `cert_B11_ci_eq_n4` is a membership sample). All axioms lie in `{propext, Classical.choice, Quot.sound}` and are re-checked with `lake env leanchecker --fresh MonomialProductCMType`.

## Review Status

Blind Round 2 review (`gpt-6.3-astra`, `xhigh`) on commit `b3788b4dd8d416dbf00c68852f5b1655971decff` (CI run `50498403097`) scored **9.0/10** (`rigor 9.4`, `novelty 8.9`, `clarity 8.5`, `computational/formal integrity 8.8`), `MINOR_REVISION`, **0 MAJOR UMOs, 6 MINOR UMOs**. A post-R2 patch repairs all 6 minor items and synchronizes this README without running a third review round.
