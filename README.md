# Sharp Lower Bounds and Equality Rigidity for the Cohen-Macaulay Type and Generator Counts of Products of Monomial Ideals

Author: Lluis Eriksson
License: MIT

Complete, unconditional, characteristic-free resolution of the monomial case of Huneke's question cited in Herzog, Mohammadi Saem, and Zamani (arXiv:1707.07302; *Int. J. Algebra Comput.* 29, 2019, Section 4), together with equality rigidity and sharp $k$-fold extensions across all dimensions:

- **Theorem 1.1:** `type(S / IJ) >= n` for all `n >= 1` and all proper height-`n` monomial ideals `I, J` in `K[x_1,...,x_n]` (sharp, attained by `I = J = m`), plus exact structural constraints on every minimal irreducible decomposition at equality.
- **Theorem 1.2:** Complete if-and-only-if equality characterization for complete-intersection monomial ideals `I = (x_1^{a_1},...,x_n^{a_n})`, `J = (x_1^{b_1},...,x_n^{b_n})`.
- **Theorem 1.3:** Sharp `k`-fold Newton-polygon bound in `K[x,y]`: `mu(I_1...I_k) >= 1 + sum_r t(I_r) >= k + 1` and `type = mu - 1 >= sum_r t(I_r) >= k`, necessary equality conditions, and exact common-slope iff characterization (`k >= 2`).
- **Theorem 1.4:** Full-support minimal generators for all `k >= d >= 1` via coercive log-tropical optimization, strict hyperplane separation, and Hall's marriage theorem.
- **Theorem 1.5:** All-`(n,k)` minimal generator bound matching `C(n+k-1, k)` whenever `n <= 2` or `k <= 3`.
- **Theorem 1.6:** Socle-corner lifting (`type(S / I_1...I_k) >= max(n, k)` for `n, k >= 2`) and arbitrary-height localization extension.

## Verification Layers

- `paper/main.tex` and `paper/main.pdf`: Self-contained analytical proofs (14 pages, 0 LaTeX warnings/overfull/underfull).
- `verify/verify_zero_float.py` + `verify/ast_audit.py`: Exact integer/`Fraction` checks, AST `(0, 0, 0)`.
- `verify/hp_check.py`: 50-digit `mpmath` KKT residual checks on 6 families.
- `verify/check_tex_parity.py`: Parses actual table cells of Tables 1 to 4 against verified JSON/audit outputs.
- `tests/test_monomial_products.py`: 7 `pytest -W error` tests.
- `lean/MonomialProductCMType.lean`: Pure-`Init` Lean 4.36.0 formalization of 30 audited declarations (20 universal theorems + 10 zero-axiom kernel certificates, all axioms in `{propext, Classical.choice, Quot.sound}`, re-checked with `leanchecker` in fresh mode).
