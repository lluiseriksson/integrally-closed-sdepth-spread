# integrally-closed-sdepth-spread

Explicit decompositions, elementary binary rank-3 classification, and analytic-spread obstructions for **S. A. Seyed Fakhari's Conjecture 2.6** (*Collect. Math.* 64 (2013), 351-362, `arXiv:1205.6971`):

> For every nonzero proper integrally closed monomial ideal $I \subsetneq S = \mathbb{K}[x_1,\dots,x_n]$ with analytic spread $\ell(I)$,
> $\operatorname{sdepth}_S(S/I) \ge n - \ell(I)$ and $\operatorname{sdepth}_S(I) \ge n - \ell(I) + 1$.

**Author:** Lluis Eriksson  
**License:** MIT

## Summary of Contents

- **Baseline synthesis (Theorem 3.2):** Combining Hoa-Trung (*Acta Math. Vietnam.* 43 (2018), Lemma 1.5) with results of Apel (2003), Bruns-Krattenthaler-Uliczka (2010), Katthan-Seyed Fakhari (2014), Ichim-Katthan-Moyano Fernandez (2016), and Katthan (2014) yields Conjecture 2.6 for all nonzero proper integrally closed monomial ideals with $n \le 4$, $\ell(I) \le 2$, $\ell(I) \ge n - 1$, or $\mu(I) \le 6$.
- **Explicit 2-monomial-reduction decomposition (Theorem 4.1):** Self-contained finite Stanley decompositions in all dimensions for $\overline{(x^a, x^b)}$ via ceiling parametrization and principal successive colons.
- **Binary rank-3 classification and spread-3 maximality (Theorem 5.1(c)):** Complete elementary hand proof showing max size 4, unique maximal class $x_E(x_A,x_B)(x_C,x_D)$, no 5th generator at spread 3, and explicit tensor-product bounds.
- **Saturation monotonicity and exact obstructions (Theorems 6.1 and 6.2):** Self-contained affine-algebra proof of $\ell_{S'}((I : x_i^\infty) \cap S') \le \ell_S(I)$; 3-variable rank-equality single-colon counterexample $\overline{(z^3, x^2 y^2)}$ and 4-variable counterexample $\overline{(y^3, x^3 z^3 w)}$; and explicit 4-variable integrally closed coordinate-restriction obstruction (15 integral vertices, 29-digit scaling $D$) with $\ell_S(I) = \ell_{S_i}(I \cap S_i) = 3$ for all $i \in \{0,1,2,3\}$.

## Verification Layers

- **Exact Python script (`scripts/verify_zero_float.py`):** 24 small plus 1 eight-variable reduction check, 255-subset binary rank-3 check, 4-variable colon check, and 70-tuple rational vertex enumeration of $P(1)$; generates `data/results.json`.
- **50-digit check (`scripts/hp_check.py`):** `mpmath` corroboration of Theorems 6.1(c) and 6.2(b) arithmetic and exact normalized centroid slacks $\sigma_M(i), \sigma_x(i)$.
- **Regression suite (`tests/test_certificates.py`):** `pytest -W error`.
- **Pure-`Init` Lean 4.36.0 (`lean/IntegrallyClosedSdepth.lean`, `lean/AuditAxioms.lean`):** 42 audited declarations, `warningAsError = true`, `leanchecker --fresh`, zero `sorry`/`axiom`/`native_decide`, axioms inside `{propext, Classical.choice, Quot.sound}`.
- **TeX parity (`scripts/check_tex_parity.py`):** Verifies verbatim parity between `paper/main.tex`, `data/results.json`, and `lean/AuditAxioms.lean`.
- **Checksums (`SHA256SUMS`):** LF-normalized manifest checked in CI.

## Reproduce

```bash
python3 scripts/verify_zero_float.py
python3 scripts/hp_check.py
pytest -W error -q
python3 scripts/check_tex_parity.py
lake build && lake env lean lean/AuditAxioms.lean
lake env leanchecker --fresh IntegrallyClosedSdepth
sha256sum -c SHA256SUMS
```
