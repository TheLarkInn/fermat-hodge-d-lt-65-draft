import Mathlib

/-!
# Turn 113 — FIVEFOLD CONIVEAU-2 SYSTEMATIC AUDIT:
# EXPLICIT CONIC BUNDLES FOR `W_5^{(6)}(xi_68)` & `W_5^{(2)}(xi_69)` OVER RATIONAL TORIC `B_3`
# + EXHAUSTIVE `0 / 490` `T_3 × S_2` RATIONAL-SURFACE SPLIT OBSTRUCTION ACROSS ALL 14 FIVEFOLDS!

Zero-cheat Lean 4.36.0 / Mathlib formalization (`0 sorry`, `0 native_decide`, `0 custom axioms`,
`#print axioms ⊆ {propext, Classical.choice, Quot.sound}`).
-/

namespace HodgeTurn113

/-- Exact witness check that a cyclic quotient surface `S = (a0,a1,a2,a3)` mod `m` has `p_g >= 1`
    (short-circuiting on the first holomorphic `(2,0)` eigenform `k`!). -/
def hasPgPos (m : ℕ) (S : List ℕ) : Bool :=
  (List.range m).any fun k =>
    k > 0 &&
    S.all (fun x => (k * x) % m != 0) &&
    (S.foldl (fun acc x => acc + (k * x) % m) 0) == m

/-- Check that EVERY broken `5 + 4 → 7` split (`S_2 = sub3 ++ [u]`, `u = -sum(sub3) mod m != 0`)
    of a 7-tuple fivefold `W` mod `m` has `p_g(S_2) >= 1` (zero rational-surface splits!). -/
def allBroken5Plus4HavePosPg (m : ℕ) (W : List ℕ) : Bool :=
  ((List.range 128).filter (fun mask =>
      ((List.range 7).filter (fun i => (mask >>> i) % 2 == 1)).length == 3)).all fun mask =>
    let sub3 := ((List.range 7).filter (fun i => (mask >>> i) % 2 == 1)).map (fun i => W.getD i 0)
    let u := (m - (sub3.foldl (· + ·) 0) % m) % m
    u == 0 || hasPgPos m (sub3 ++ [u])

private lemma pow68_W6_id {R : Type*} [CommRing R] (c0 c1 c3 z0 u v Z : R)
    (hB3 : z0 ^ 68 = c0 ^ 9 * c1 ^ 13 * c3 ^ 45) :
    (c0 * v) ^ 9 * (c1 * u ^ 2) ^ 13 * (v ^ 2) ^ 41 * (c3 * v) ^ 45 *
      u ^ 48 * (Z ^ 4) ^ 51 * (u ^ 2) ^ 65 = (z0 * u ^ 3 * v ^ 2 * Z ^ 3) ^ 68 := by
  simp only [mul_pow]
  rw [hB3]
  ring

/-- Theorem 1 (EXPLICIT CONIC BUNDLE OVER `P^1_Z × B_3` FOR PURE LEVEL-1 FIVEFOLD
    `W_5^{(6)} = (9, 13, 41, 45, 48, 51, 65)` OF `xi_68` ON `X_{68}^5` OVER ANY `CommRing R`!):
    Over the rational toric base 3-fold `B_3 : z0^68 = c0^9 * c1^13 * c3^45`, the explicit conic bundle
      `(c1 + 1) * u^2 + u + v^2 + (c0 + c3) * v + Z^4 = 0`
    maps identically onto `W_5^{(6)} : z^68 = X0^9 X1^13 X2^41 X3^45 X4^48 X5^51 X6^65` on `∑ X_j = 0`! -/
theorem cert_xi68_W5_6_explicit_conic_bundle_over_B3
    {R : Type*} [CommRing R] (c0 c1 c3 z0 u v Z : R)
    (hB3 : z0 ^ 68 = c0 ^ 9 * c1 ^ 13 * c3 ^ 45)
    (hconic : (c1 + 1) * u ^ 2 + u + v ^ 2 + (c0 + c3) * v + Z ^ 4 = 0) :
    let X0 : R := c0 * v
    let X1 : R := c1 * u ^ 2
    let X2 : R := v ^ 2
    let X3 : R := c3 * v
    let X4 : R := u
    let X5 : R := Z ^ 4
    let X6 : R := u ^ 2
    let z  : R := z0 * u ^ 3 * v ^ 2 * Z ^ 3
    (X0 + X1 + X2 + X3 + X4 + X5 + X6 = 0) ∧
    (X0 ^ 9 * X1 ^ 13 * X2 ^ 41 * X3 ^ 45 * X4 ^ 48 * X5 ^ 51 * X6 ^ 65 = z ^ 68) := by
  dsimp only
  constructor
  · linear_combination hconic
  · exact pow68_W6_id c0 c1 c3 z0 u v Z hB3

private lemma pow138_W2_id {R : Type*} [CommRing R] (c1 c4 c5 z0 u v Z : R)
    (hB3 : z0 ^ 138 = c1 ^ 49 * c4 ^ 111 * c5 ^ 120) :
    (1 : R) ^ 7 * c1 ^ 49 * (v ^ 2) ^ 69 * (Z ^ 3) ^ 92 * (u ^ 3) ^ 104 *
      c4 ^ 111 * (c5 * u ^ 2) ^ 120 = (z0 * v * Z ^ 2 * u ^ 4) ^ 138 := by
  simp only [mul_pow]
  rw [hB3]
  ring

/-- Theorem 2 (EXPLICIT CUBIC-SURFACE LINE-SLICE CONIC BUNDLE OVER `P^1_lam × B_3` FOR
    `W_5^{(2)} = (7, 49, 69, 92, 104, 111, 120)` OF `xi_69` ON `X_{138}^5` OVER ANY `CommRing R`!):
    Slicing the smooth cubic-surface bundle `Z^3 + v^2 + u^3 + c5*u^2 + (1 + c1 + c4) = 0` over
    the rational toric 3-fold `B_3 : z0^138 = c1^49 * c4^111 * c5^120` by planes `Z = -u + lam`
    through the rational line `{w = 0, Z = -u}` yields the explicit conic bundle
      `v^2 + (c5 + 3*lam)*u^2 - 3*lam^2*u + (lam^3 + 1 + c1 + c4) = 0`
    mapping identically onto `W_5^{(2)}`! -/
theorem cert_xi69_W5_2_cubic_surface_line_slice_conic_bundle
    {R : Type*} [CommRing R] (c1 c4 c5 z0 lam u v : R)
    (hB3 : z0 ^ 138 = c1 ^ 49 * c4 ^ 111 * c5 ^ 120)
    (hconic : v ^ 2 + (c5 + 3 * lam) * u ^ 2 - 3 * lam ^ 2 * u + (lam ^ 3 + 1 + c1 + c4) = 0) :
    let Z  : R := -u + lam
    let X0 : R := 1
    let X1 : R := c1
    let X2 : R := v ^ 2
    let X3 : R := Z ^ 3
    let X4 : R := u ^ 3
    let X5 : R := c4
    let X6 : R := c5 * u ^ 2
    let z  : R := z0 * v * Z ^ 2 * u ^ 4
    (X0 + X1 + X2 + X3 + X4 + X5 + X6 = 0) ∧
    (X0 ^ 7 * X1 ^ 49 * X2 ^ 69 * X3 ^ 92 * X4 ^ 104 * X5 ^ 111 * X6 ^ 120 = z ^ 138) := by
  dsimp only
  constructor
  · linear_combination hconic
  · exact pow138_W2_id c1 c4 c5 z0 u v (-u + lam) hB3

/-- Theorem 3 (Exhaustive `0 / 490` Item-(B) `T_3 × S_2` Rational-Surface Split Obstruction Across ALL 14 Fivefolds):
    Certifies that across ALL 6 pure level-1 fivefolds of `xi_68 (68)`, ALL 4 of `xi_69 (138)`, and
    ALL 4 `7+3→8` fivefolds of `xi_68 (204)` (`14 × 35 = 490` broken `5+4→7` splits total), EVERY
    single surface factor `S_2` has `p_g(S_2) >= 1` (zero rational-surface splits)! -/
theorem cert_itemB_all_14_fivefolds_zero_rational_surface_splits :
    allBroken5Plus4HavePosPg 68  [1, 29, 40, 41, 51, 53, 57] = true ∧
    allBroken5Plus4HavePosPg 68  [1, 5, 9, 13, 51, 61, 64] = true ∧
    allBroken5Plus4HavePosPg 68  [5, 9, 13, 28, 45, 51, 53] = true ∧
    allBroken5Plus4HavePosPg 68  [1, 5, 13, 28, 45, 51, 61] = true ∧
    allBroken5Plus4HavePosPg 68  [9, 13, 41, 45, 51, 53, 60] = true ∧
    allBroken5Plus4HavePosPg 68  [9, 13, 41, 45, 48, 51, 65] = true ∧
    allBroken5Plus4HavePosPg 138 [19, 37, 69, 79, 92, 124, 132] = true ∧
    allBroken5Plus4HavePosPg 138 [7, 49, 69, 92, 104, 111, 120] = true ∧
    allBroken5Plus4HavePosPg 138 [7, 20, 69, 92, 111, 121, 132] = true ∧
    allBroken5Plus4HavePosPg 138 [1, 69, 72, 92, 99, 109, 110] = true ∧
    allBroken5Plus4HavePosPg 204 [14, 53, 77, 157, 161, 169, 185] = true ∧
    allBroken5Plus4HavePosPg 204 [13, 54, 77, 157, 161, 169, 185] = true ∧
    allBroken5Plus4HavePosPg 204 [13, 53, 77, 157, 162, 169, 185] = true ∧
    allBroken5Plus4HavePosPg 204 [13, 53, 77, 157, 161, 170, 185] = true := by
  decide

end HodgeTurn113
