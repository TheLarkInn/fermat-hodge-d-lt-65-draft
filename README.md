# DRAFT — Fermat Varieties of Degree `d < 65` (`d = 44, 51, 52`) & Lean 4.36.0 Arithmetic/Birational Certificates

> **STATUS: DRAFT PREPRINT — PENDING INDEPENDENT SPECIALIST ALGEBRAIC-GEOMETRY REVIEW.**
> **SCOPE WARNING:** This is **NOT** a proof of the general Clay Millennium Prize Hodge Conjecture. It studies only a narrow finite-degree special case — the three remaining open degrees `d = 44, 51 (lifted to 102), 52` for Fermat and weighted Fermat varieties of degree `d < 65` left open in Miranda, Movasati, Rufino, and Villaflor, *Lengths of Hodge characters in Fermat varieties* (`arXiv:2609.27301v2`, Sept 26, 2026). Even for Fermat varieties alone, infinitely many degrees `d >= 65` remain open.

## What Is Machine-Verified vs. What Requires Human Review
Please read [`SPECIALIST_REVIEW_DOSSIER.md`](./SPECIALIST_REVIEW_DOSSIER.md) first:
- **Machine-verified in Lean 4.36.0 (`lean/*.lean`, 14 modules, 63 cumulative theorems, `0 sorry / 0 native_decide`, standard axioms only):** finite arithmetic, toric Farkas/Jacobian inequalities, exact `Z`-Smith Normal Form (`B_d / (D_d + S~_d) = 0`), zero `(3,0)` Galois conjugate counts, explicit elementary conic-bundle birational equations over arbitrary fields, and the `0 / 12,733,200` abelian threefold no-go across `21` open `d >= 65` levels.
- **Requires human algebraic-geometer audit (`paper_hodge_fermat_d_lt_65.tex`):** Mathlib does not formalize Grothendieck's Hodge theory, Shioda's inductive theorem, or Beauville's coniveau theorem; the prose geometric bridge connecting the Lean-verified arithmetic/birational algebra to Shioda's inductive broken-join theorem must be critically checked by specialists before any claim is considered established.

## Contents
- `paper_hodge_fermat_d_lt_65.tex`: Draft LaTeX manuscript (38.6 KB)
- `SPECIALIST_REVIEW_DOSSIER.md`: Explicit boundary between Lean-verified facts and prose geometric claims
- `lean/`: All 14 Lean 4.36.0 modules (`HodgeTurn103..113*.lean`, `HodgeX51CompleteProof.lean`, etc.)
- `SHA256SUMS.txt`: Immutable artifact checksums
- `CITATION.cff`: Citation metadata
