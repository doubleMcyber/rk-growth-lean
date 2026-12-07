import RK9Lower.Statement

/-!
# Growth of the minimal stage count of explicit Runge-Kutta methods: the statements

This file states, as propositions with no proofs, the two growth bounds of the K_rk9 lane:
`a(p) = Θ(p^{3/2})`, where `a(p)` is the least number of stages of an explicit Runge-Kutta method
with real coefficients of order `p` (OEIS A187102). It contains no theorems and no axioms.

It reuses, unchanged, the definitions that were reviewed for `a(9) = 13`:
* `RK9.HasOrder A b p` (frozen `RK9/Statement.lean`, sha256 a64ac9e1...): `elementaryWeight A b t =
  1 / density t` for every rooted tree `t` with at most `p` vertices, with nodes `c = A 1`.
* `RK9.IsExplicit A`: `A i j = 0` whenever `i ≤ j`.
* `RK9Lower.OrderStages p` (`RK9Lower/Statement.lean`): the set of `s` such that some explicit real
  `s`-stage tableau has order `p`.
Nothing in these definitions depends on `p = 9`; `growlean/ARCHITECTURE.md` and
`notes/GROWLEAN_STATEMENT.md` record the check for general `p`.

Sources of the constants (lane worktree `K_rk9_quad`):
* Lower bound, `notes/GROWTH_P32_PROOF.md` section 4 (blind review SOUND, `K_rk9_p32R/notes/P32_REVIEW.md`):
  with `d = ⌊(p-1)/2⌋`, every `s`-stage explicit method of order `p` has
  `s ≥ (2/(3√8)) d^{3/2} - 5d/4`; the integer form `p^3 ≤ 576 s^2` for `p ≥ 256`; and
  `liminf a(p)/p^{3/2} ≥ 1/12`.
* Upper bound, `notes/QUAD_SHARP_PROOF.md` section 4 (blind review SOUND, `K_rk9_quadR/notes/QUAD_REVIEW.md`):
  for every integer `p ≥ 1` a rational explicit tableau of order `p` with at most `201 p^{3/2}`
  stages, and `limsup a(p)/p^{3/2} ≤ 53`.

Conventions. The exponent `3/2` is the real power `x ^ ((3 : ℝ) / 2)` of `Real.rpow`, applied only
to `x ≥ 0`, where it equals `x * √x` (`RK9Growth.Basic.rpow_threeHalves`). Natural numbers are cast
to `ℝ` before any division or real power. All claims except `GrowthLowerLiminfClaim` and
`ThetaAsymptoticsClaim` quantify over `OrderStages p` directly, so they do not depend on the value
`sInf ∅ = 0` that `a p` takes if `OrderStages p` were empty. Those two are stated with `a` and are
faithful only together with an upper bound (`OrderStagesNonemptyClaim` follows from
`GrowthUpperClaim`); their docstrings say how they are derived.

Statement change of 2026-12-05 (review glR, findings F1-F3): `GrowthFullClaim` now also contains
`GrowthUpperRationalClaim` and `GrowthUpperAsymClaim`; the previous bundle is kept unchanged as
`GrowthFullClaimV1`, and `RK9Growth.Basic.fullV1_of_full` derives it from the new one. Only
docstrings changed otherwise. Old and new text are recorded in `notes/GROWLEAN_STATEMENT.md`.
-/

namespace RK9Growth

open RK9 RK9Lower

/-- `a p`, OEIS A187102(p): the least number of stages of an explicit real Runge-Kutta method of
order `p`. `sInf` of the empty set of naturals is `0`, so `a p` has this meaning only when
`OrderStages p` is nonempty (`OrderStagesNonemptyClaim`, implied by `GrowthUpperClaim`). With these
definitions `OrderStages 0` is every `s` and `a 0 = 0`; OEIS starts at `p = 1`. -/
noncomputable def a (p : ℕ) : ℕ := sInf (OrderStages p)

/-- `d(p) = ⌊(p - 1)/2⌋` for `p ≥ 1` (natural-number division and subtraction; `halfDeg 0 = 0`).
The lower-bound proof separates polynomials through degree `d(p)`. -/
def halfDeg (p : ℕ) : ℕ := (p - 1) / 2

/-! ## Basic claims -/

/-- For every order there is an explicit real Runge-Kutta method. -/
def OrderStagesNonemptyClaim : Prop := ∀ p : ℕ, (OrderStages p).Nonempty

/-- `a(1) = 1`, `a(2) = 2`, `a(3) = 3`, `a(4) = 4` (OEIS A187102). -/
def SmallValuesClaim : Prop :=
  IsLeast (OrderStages 1) 1 ∧ IsLeast (OrderStages 2) 2 ∧ IsLeast (OrderStages 3) 3 ∧
    IsLeast (OrderStages 4) 4

/-- The literature values `a(5) = 6`, `a(6) = 7`, `a(7) = 9`, `a(8) = 11` (Butcher; OEIS
A187102). Stated for reference and for consistency checks only; not proved here. -/
def KnownValuesClaim : Prop :=
  IsLeast (OrderStages 5) 6 ∧ IsLeast (OrderStages 6) 7 ∧ IsLeast (OrderStages 7) 9 ∧
    IsLeast (OrderStages 8) 11

/-! ## Lower bound (GROWTH_P32_PROOF.md) -/

/-- The finite inequality of GROWTH_P32_PROOF.md section 4: every explicit real `s`-stage method of
order `p` has `s ≥ (2/(3√8)) d^{3/2} - 5d/4` with `d = ⌊(p-1)/2⌋`. For `p ≤ 2` the right side
is `0` and for `3 ≤ p ≤ 58` it is negative, so for `p ≤ 58` the claim says nothing. -/
def GrowthLowerFiniteClaim : Prop :=
  ∀ p s : ℕ, s ∈ OrderStages p →
    2 / (3 * Real.sqrt 8) * (halfDeg p : ℝ) ^ ((3 : ℝ) / 2) - 5 * (halfDeg p : ℝ) / 4 ≤ (s : ℝ)

/-- The integer form of GROWTH_P32_PROOF.md section 4: `p^3 ≤ 576 s^2` (that is,
`s ≥ p^{3/2}/24`) for every `p ≥ 256` and every explicit real `s`-stage method of order `p`. -/
def GrowthLowerIntClaim : Prop :=
  ∀ p s : ℕ, 256 ≤ p → s ∈ OrderStages p → p ^ 3 ≤ 576 * s ^ 2

/-- `liminf_{p→∞} a(p)/p^{3/2} ≥ 1/12`, written without `liminf` and without `a`: for every
`ε > 0`, from some order on, every explicit real method of order `p` has at least
`(1/12 - ε) p^{3/2}` stages. -/
def GrowthLowerClaim : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ p s : ℕ, P ≤ p → s ∈ OrderStages p →
    (1 / 12 - ε) * (p : ℝ) ^ ((3 : ℝ) / 2) ≤ (s : ℝ)

/-- The same bound with Mathlib's `Filter.liminf` and `a`. In `ℝ`, `liminf` of a sequence that is
not bounded above eventually is a junk value, so this form is faithful only together with an upper
bound; `RK9Growth.Basic.lowerLiminf_of_upper_lower` derives it from `GrowthUpperClaim` and
`GrowthLowerClaim`. -/
def GrowthLowerLiminfClaim : Prop :=
  (1 : ℝ) / 12 ≤
    Filter.liminf (fun p : ℕ => (a p : ℝ) / (p : ℝ) ^ ((3 : ℝ) / 2)) Filter.atTop

/-! ## Upper bound (QUAD_SHARP_PROOF.md) -/

/-- QUAD_SHARP_PROOF.md section 4: for every integer `p ≥ 1` there is an explicit real method of
order `p` with at most `201 p^{3/2}` stages. No small-`p` exception. -/
def GrowthUpperClaim : Prop :=
  ∀ p : ℕ, 1 ≤ p → ∃ s ∈ OrderStages p, (s : ℝ) ≤ 201 * (p : ℝ) ^ ((3 : ℝ) / 2)

/-- The same bound in natural numbers: `s^2 ≤ 201^2 p^3`. Equivalent to `GrowthUpperClaim`
(`RK9Growth.Basic.upper_iff_upperNat`). -/
def GrowthUpperNatClaim : Prop :=
  ∀ p : ℕ, 1 ≤ p → ∃ s ∈ OrderStages p, s ^ 2 ≤ 201 ^ 2 * p ^ 3

/-- The construction gives rational coefficients. This strengthening implies `GrowthUpperClaim`
(`RK9Growth.Basic.upper_of_upperRational`). -/
def GrowthUpperRationalClaim : Prop :=
  ∀ p : ℕ, 1 ≤ p → ∃ s : ℕ, (s : ℝ) ≤ 201 * (p : ℝ) ^ ((3 : ℝ) / 2) ∧
    ∃ (A : Matrix (Fin s) (Fin s) ℚ) (b : Fin s → ℚ),
      IsExplicit (A.map (fun x : ℚ => (x : ℝ))) ∧
        HasOrder (A.map (fun x : ℚ => (x : ℝ))) (fun i => (b i : ℝ)) p

/-- The asymptotic remark of QUAD_SHARP_PROOF.md section 4, `limsup a(p)/p^{3/2} ≤ 53`, written
without `limsup`: for every `ε > 0`, from some order on, some explicit real method of order `p` has
at most `(53 + ε) p^{3/2}` stages. Secondary; the reviews checked the constant 201, and the
lane's headline does not use 53. -/
def GrowthUpperAsymClaim : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ p : ℕ, P ≤ p →
    ∃ s ∈ OrderStages p, (s : ℝ) ≤ (53 + ε) * (p : ℝ) ^ ((3 : ℝ) / 2)

/-! ## Both bounds -/

/-- `a(p) = Θ(p^{3/2})` in the form the written proofs give: the liminf lower bound `1/12` and the
upper bound `201 p^{3/2}` for every `p ≥ 1`. -/
def ThetaClaim : Prop := GrowthLowerClaim ∧ GrowthUpperClaim

/-- The bundle frozen on 2026-12-04 (`05878cb`), kept unchanged for reference: the three lower forms
and the `201 p^{3/2}` upper bound. It omits the rational coefficients and the `limsup ≤ 53` remark
of QUAD_SHARP_PROOF.md (review glR, F1); `GrowthFullClaim` adds them. -/
def GrowthFullClaimV1 : Prop :=
  GrowthLowerFiniteClaim ∧ GrowthLowerIntClaim ∧ GrowthLowerClaim ∧ GrowthUpperClaim

/-- Everything the two written proofs state, in the forms above: the finite, integer and
asymptotic lower bounds, the `201 p^{3/2}` upper bound with rational coefficients (which implies
`GrowthUpperClaim`, `RK9Growth.Basic.upper_of_upperRational`), and `limsup a(p)/p^{3/2} ≤ 53` in the
form `GrowthUpperAsymClaim`. The `liminf` and `IsTheta` forms follow (`RK9Growth.Basic`). -/
def GrowthFullClaim : Prop :=
  GrowthLowerFiniteClaim ∧ GrowthLowerIntClaim ∧ GrowthLowerClaim ∧ GrowthUpperRationalClaim ∧
    GrowthUpperAsymClaim

/-- Mathlib's reading of `a(p) = Θ(p^{3/2})`. `RK9Growth.Basic.thetaAsymptotics_of_theta` derives it
from `ThetaClaim`. -/
def ThetaAsymptoticsClaim : Prop :=
  Asymptotics.IsTheta Filter.atTop (fun p : ℕ => (a p : ℝ)) (fun p : ℕ => (p : ℝ) ^ ((3 : ℝ) / 2))

end RK9Growth
