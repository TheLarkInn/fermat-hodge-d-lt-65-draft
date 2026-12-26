# Specialist Algebraic-Geometry Review Dossier (DRAFT — NOT A MILLENNIUM PRIZE CLAIM)

**Manuscript:** `paper_hodge_fermat_d_lt_65.tex` (38.6 KB)
**Scope:** Specialized finite-degree claim targeting the 3 remaining open exceptions `d = 44, 51 (lifted to 102), 52` for Fermat and weighted Fermat varieties of degree `d < 65` left open in Miranda, Movasati, Rufino, Villaflor, *Lengths of Hodge characters in Fermat varieties*, `arXiv:2609.27301v2` (Sept 26, 2026).
**Status:** **DRAFT — PENDING INDEPENDENT HUMAN ALGEBRAIC-GEOMETER REVIEW.** Even for Fermat varieties alone, infinitely many degrees `d >= 65` remain open (and our computations show a sharp phase-transition obstruction `0 / 12,733,200` for abelian threefold broken joins across 21 levels `d >= 65`).

## Clear Separation: What Lean 4.36.0 Verified vs. What Requires Human Review

### A. Machine-Verified in Lean 4.36.0 (`RC=0`, `0 sorry`, `0 native_decide`, standard axioms only)
1. **Arithmetic / Farkas / Toric Jacobian Identities** (`HodgeTurn108..113*.lean`, 63 cumulative theorems):
   - Exact homogeneity weights, `deg(f) = k*(sum a_i / m) - 4n`, `sum y_i = 1`, toric Jacobian inequalities `v · y >= 1` for all Laurent exponents `c_i in Z`, smooth-chart unimodular/index determinant `|det|`, and zero `(3,0)` Galois conjugates (`h^{3,0} = 0`) on the constructed quotient threefolds.
2. **Exact `Z`-Smith Normal Form** (`B_d / (D_d + S~_d) = 0`):
   - Verified that adjoining the `xi_44`, `xi_51` (`d=102`), and `xi_52` classes annihilates the `[2]` torsion quotient in `arXiv:2609.27301v2` Tables 2 & 4 verbatim.
3. **Explicit Elementary Birational Conic-Bundle Equations over Any `Field K`**:
   - E.g. for `xi_44`: explicit degree-1 conic-bundle birational isomorphism `Z^2 + c_2 W^2 + (1 + c_4^3 / c_2^{19}) W + c_4 = 0` over `K(c_2, c_4)` (and analogous explicit bundles for `xi_52 T1` and `xi_44 T2_alt`) checked algebraically in Lean.

### B. Prose Geometric Bridge (MUST Be Audited by a Human Algebraic Geometer)
Mathlib does **not** currently formalize Grothendieck's Hodge theory, Shioda's inductive theorem, or Beauville's coniveau theorem for conic bundles. Therefore a specialist should specifically scrutinize:
1. **Resolution of singularities & coniveau-1 on all 6 quotient threefolds:** Verify that every smooth projective model `T~` of each quotient threefold across `d = 44, 102, 52` genuinely satisfies `H^3(T~, Q) subset H^1(C)(-1)` (confirming no subtle singular-fiber / toric-boundary resolution issue, and prioritizing explicit elementary conic-bundle models over MMP/Farkas invocations wherever possible).
2. **Non-vanishing & Galois equivariance of the broken-join pullback `T_1 x T_2 ---> X_m^6`:** Verify that the induced morphism of rational Hodge structures is nonzero on the exact `xi`-eigenspace (`H^6(X_m^6)_xi`) and compatible with Shioda's inductive structure and Lefschetz `(1,1)` on `C_1 x C_2`.
3. **Literature overlap:** Confirm against `arXiv:2609.27301v2`, `arXiv:2608.18134v1` (Jumagulov, odd fourfolds `<= 199`), and any post-Sept-2026 preprints outside `math.AG`/`math.NT`.
