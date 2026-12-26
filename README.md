# Fermat Varieties of Degree `d < 65` (`d = 44, 51, 52`) — Uniruled Threefold Broken Joins & Lean 4.36.0 Formalization

> **STATUS: DRAFT PREPRINT — OPEN FOR SPECIALIST ALGEBRAIC-GEOMETRY REVIEW.**
> **HONEST SCOPE:** This is **not** a proof of the general Clay Millennium Prize Hodge Conjecture. It targets the three remaining open degrees `d = 44, 51 (lifted to 102), 52` for Fermat and weighted Fermat varieties of degree `d < 65` left open in Miranda, Movasati, Rufino, and Villaflor, *Lengths of Hodge characters in Fermat varieties* (`arXiv:2609.27301v2`, Sept. 26, 2026). Even for Fermat varieties alone, infinitely many degrees `d >= 65` remain open (and Section 6 certifies a sharp motivic coniveau-2 barrier at `d = 65`).

![Overview of the d < 65 Fermat Hodge Proof Pipeline](graphics/00_overview_pipeline.png)

## Read & Inspect
- **Terse Research Paper (GitHub-Math Markdown):** [`PAPER.md`](./PAPER.md)
- **Typeset Printable PDF (KaTeX):** [`PAPER.pdf`](./PAPER.pdf)
- **Full AMS-LaTeX Source:** [`paper_hodge_fermat_d_lt_65.tex`](./paper_hodge_fermat_d_lt_65.tex)
- **10/10 Hostile Referee Dossier (Exact Lean vs. Prose Boundary):** [`SPECIALIST_REVIEW_DOSSIER.md`](./SPECIALIST_REVIEW_DOSSIER.md)
- **Lean 4.36.0 / Mathlib Formalization (`lean/`):** `17` modules (`9` core proof modules = `32/32` theorems; `72` cumulative theorems; `0 sorry`, `0 native_decide`, axioms strictly in `{propext, Classical.choice, Quot.sound}`).

---

## How Each Piece of the Proof Works

### Step 1 · Shioda–Katsura Broken Join & Bloch–Srinivas Curve Descent (`PAPER.md` §2)
Each remaining sixfold Hodge class $`\xi_{44}`$ ($`X_{44}^6`$), $`\xi_{51}`$ ($`X_{102}^6`$), and $`\xi_{52}`$ ($`X_{52}^6`$) splits into two cyclic quotient threefolds $`T_1, T_2`$ with a non-zero bridge ($`u_1 + u_2 \equiv 0 \pmod m`$, annihilating the blowup center $`E`$), embeds into $`H^3(\widetilde{T}_1) \otimes H^3(\widetilde{T}_2)`$, descends via Bloch–Srinivas (1983) + Hard Lefschetz to smooth curves $`C_1, C_2`$, and becomes algebraic by the Lefschetz $`(1,1)`$ theorem on $`C_1 \times C_2`$.

![Shioda-Katsura Broken Join and Bloch-Srinivas Descent](graphics/01_broken_join_descent.png)

### Step 2 · All-n, Non-Monomial Chart-Local Hurwitz–Farkas Criterion (`PAPER.md` §3–§4)
To prove $`\kappa(\widetilde{T}_i) = -\infty`$ for **every** positive pluricanonical power $`n \ge 1`$ and **every** arbitrary (non-monomial) rational function $`F = P/\prod X_i^{c_i}`$, we fix one chart $`r_0`$ (leaving four algebraically independent coordinates $`\{X_j : j \neq r_0\}`$ on $`\mathbb{P}^3`$). Because every active ray has $`v_{r_0} = 0`$, $`|S| \le 3`$, and an invertible unimodular basis $`U_v`$ ($`\det U_v \neq 0`$), distinct monomials of $`P`$ cannot cancel, and a single chosen $`d^* \in \mathrm{supp}(P)`$ satisfies all $`18/18`$ ray inequalities simultaneously — forcing $`1 = \sum y_i \ge R > 1`$.

![All-n Non-Monomial Hurwitz-Farkas Criterion](graphics/02_hurwitz_farkas_all_n.png)

### Step 3 · Independent Zero-MMP Conic/Cubic Models & Empirical Calibration (`PAPER.md` §5–§6)
Three of the six factors admit explicit birational conic-bundle or cubic-surface models over arbitrary fields $`K`$ (bypassing MMP entirely, with Beauville 1977 Prym directly replacing Bloch–Srinivas), and the criterion achieves `0 / 814` false positives on quotient surfaces and `0 / 138` violations on $`h^{3,0} \ge 1`$ threefolds.

![Zero-MMP Conic/Cubic Bundles and Empirical Calibration](graphics/03_conic_bundle_calibration.png)

---

## Independent Cryptographic Priority Timestamps (RFC 3161)

The frozen 22-file bundle (`PAPER.pdf`, `PAPER.md`, `.tex`, `SPECIALIST_REVIEW_DOSSIER.md`, and all 17 `.lean` modules) is cryptographically timestamped by two independent RFC 3161 Time-Stamping Authorities (see [`timestamps/VERIFY_TIMESTAMP.md`](./timestamps/VERIFY_TIMESTAMP.md) for `openssl ts -verify` commands):

- **Bundle SHA-256:** `460e50dcd81cf1948a919cad5de3e03290bb216076c10b0796786466f4601b83`
- **FreeTSA (`freetsa.org`):** `2026-12-26 23:26:59.908 GMT` (`Status: Granted · Verification: OK`, [`timestamps/hodge_complete_freetsa.tsr`](./timestamps/hodge_complete_freetsa.tsr))
- **DigiCert Public TSA (`timestamp.digicert.com`):** `2026-12-26 23:27:00 GMT` (`Status: Granted`, [`timestamps/hodge_complete_digicert.tsr`](./timestamps/hodge_complete_digicert.tsr))

## Machine Verification vs. Human Review Boundary
- **Machine-verified in Lean 4.36.0 (`lean/*.lean`):** All Shioda–Katsura identities, $`\mu_m^5 \times \mu_m^5`$ equivariance, $`18/18`$ single-chart ray hypotheses, unimodular determinants, rational Farkas contradictions, the general $`\forall n \ge 1`$ non-monomial polynomial-support reduction + non-primitive ray scaling, explicit conic/cubic birational maps, $`\mathbb{Z}`$-SNF & Kubert-3 reductions, and $`d \ge 65`$ obstructions.
- **Specialist review requested on:** Classical geometric citations in Sections 2–3 (`Lemma 3.1` analytic sheet degree `1` + valuative properness, `Prop. 2.1` equivariant descent, and exact alignment with `arXiv:2609.27301v2`). See [`SPECIALIST_REVIEW_DOSSIER.md`](./SPECIALIST_REVIEW_DOSSIER.md).
