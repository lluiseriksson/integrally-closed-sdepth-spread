# integrally-closed-sdepth-spread

Structural progress and exact obstructions for **S. A. Seyed Fakhari's Conjecture 2.6** (*Collect. Math.* 64 (2013), 351-362, `arXiv:1205.6971`):

> For every nonzero proper integrally closed monomial ideal $I \subsetneq S = \mathbb{K}[x_1,\dots,x_n]$ with analytic spread $\ell(I)$,
> $\operatorname{sdepth}_S(S/I) \ge n - \ell(I)$ and $\operatorname{sdepth}_S(I) \ge n - \ell(I) + 1$.

**Author:** Lluis Eriksson  
**License:** MIT

## Main Results

1. **Theorem 1 (Top-Spread Criterion and Low-Variable Closure):** $\mathfrak{m} \in \operatorname{Ass}(S/I) \implies \ell(I) = n$, yielding $\operatorname{sdepth}_S(S/I) \ge n - \ell(I)$ for $\ell(I) \ge n - 1$, $\operatorname{sdepth}_S(I) \ge n - \ell(I) + 1$ for $\ell(I) = n$, and the full conjecture for $n \le 3$.
2. **Theorem 2 (2-Reduction Integrally Closed Ideals):** Unconditional resolution in all dimensions $n \ge 1$ and all characteristics for every integrally closed monomial ideal admitting a 2-generator reduction, via exact ceiling parametrization and explicit Stanley decompositions.
3. **Theorem 3 (Squarefree Low-Spread Classification and Elementary Bounds):** $\ell(I) = 1 \iff \mu(I) = 1$ (all monomial ideals); $\ell(I) = 2 \iff \mu(I) = 2$ (squarefree); exact classification of rank-3 $\{0,1\}$-antichains (max size 4, unique class $x_E(x_A,x_B)(x_C,x_D)$, no 5th generator at spread 3); private-variable characterization of $\operatorname{pd}_S(S/I) = \mu(I)$; elementary bounds $\operatorname{sdepth}_S(S/I) \ge n - \mu(I)$ and $\operatorname{sdepth}_S(I) \ge n - \mu(I) + 1$; and corollary covering all squarefree ideals with $\ell(I) \le 2$, all $x_E(x_A,x_B)(x_C,x_D)$, all $\mu(I) \le 4$, and all $\mu(I) = 5$ except possibly $\ell(I) = 3, \operatorname{pd}_S(S/I) = 4$.
4. **Theorem 4 (Exact Structural Separation):** Saturation satisfies $\ell_{S'}(I : x_i^\infty) \le \ell_S(I)$ universally (hence $\ell_{S'}(I : x_i) \le \ell_S(I)$ for squarefree ideals), while $I = \overline{(y^3, x^3 z^3 w)}$ has $\ell(I) = 2$ and $\ell(I : x) = 3$. Coordinate-restriction drop holds when $\ell_S(I) = \operatorname{rank}(\mathcal{G}(I))$, while an explicit 4-variable integrally closed monomial ideal (15 integral vertices scaled by 29-digit $D$) has $\ell_S(I) = \ell_{S_i}(I \cap S_i) = 3$ for all $i \in \{0,1,2,3\}$.

## Verification Layers

- **Exact zero-float Python (`scripts/verify_zero_float.py`):** AST zero-float gate `(0,0,0)`; generates `data/results.json`.
- **50-digit corroboration (`scripts/hp_check.py`):** `mpmath` verification of Theorem 4(a) and 4(b) slack margins.
- **Regression tests (`tests/test_certificates.py`):** `pytest -W error`.
- **Pure-`Init` Lean 4.36.0 (`lean/IntegrallyClosedSdepth.lean`, `lean/AuditAxioms.lean`):** 42 audited declarations, `warningAsError = true`, `leanchecker --fresh`, zero `sorry`/`axiom`/`native_decide`, axioms inside `{propext, Classical.choice, Quot.sound}`.
- **Paper parity (`scripts/check_tex_parity.py`):** Verifies verbatim parity between `paper/main.tex`, `data/results.json`, and `lean/AuditAxioms.lean`.
- **Checksums (`SHA256SUMS`):** LF-normalized manifest checked in CI.

## Reproduce Locally

```bash
python3 scripts/verify_zero_float.py
python3 scripts/hp_check.py
pytest -W error -q
python3 scripts/check_tex_parity.py
lake build
lake env lean lean/AuditAxioms.lean
lake env leanchecker --fresh IntegrallyClosedSdepth
sha256sum -c SHA256SUMS
```
