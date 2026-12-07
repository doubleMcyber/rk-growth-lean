import GrowLean.Basic
import GrowLean.Small

/-!
# Controls for the growth statements

Axiom check: `#print axioms` for every theorem is at the end of the file; the build log
must show only `propext`, `Classical.choice` and `Quot.sound`.

Each claim of `GrowLean/Statement.lean` is an instance of a template with its constant as a
parameter (`upperWith_iff`, `lowerFiniteWith_iff`, `lowerIntWith_iff`, `lowerWith_iff`, proved by
`Iff.rfl`). The controls prove, in the kernel, that false variants of the templates are false:
unconditionally where `a(1) = 1`, `a(4) = 4` or `p ≤ s` suffice, and under a named premise
(`A187102NineClaim`, `GrowthUpperClaim`, `ThetaClaim`) otherwise. The `p = 9` checks show that each
claim specialised at `p = 9` holds for, or is consistent with, `a(9) = 13`.
-/

namespace RK9Growth.Controls

open RK9 RK9Lower RK9Growth RK9Growth.Basic RK9Growth.Small

/-! ## Templates -/

def UpperWith (C : ℝ) : Prop :=
  ∀ p : ℕ, 1 ≤ p → ∃ s ∈ OrderStages p, (s : ℝ) ≤ C * (p : ℝ) ^ ((3 : ℝ) / 2)

def UpperExp (e : ℝ) : Prop :=
  ∀ p : ℕ, 1 ≤ p → ∃ s ∈ OrderStages p, (s : ℝ) ≤ 201 * (p : ℝ) ^ e

def LowerFiniteWith (K : ℝ) : Prop :=
  ∀ p s : ℕ, s ∈ OrderStages p →
    K * (halfDeg p : ℝ) ^ ((3 : ℝ) / 2) - 5 * (halfDeg p : ℝ) / 4 ≤ (s : ℝ)

def LowerIntWith (C P0 : ℕ) : Prop :=
  ∀ p s : ℕ, P0 ≤ p → s ∈ OrderStages p → p ^ 3 ≤ C * s ^ 2

def LowerWith (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ p s : ℕ, P ≤ p → s ∈ OrderStages p →
    (c - ε) * (p : ℝ) ^ ((3 : ℝ) / 2) ≤ (s : ℝ)

theorem upperWith_iff : UpperWith 201 ↔ GrowthUpperClaim := Iff.rfl
theorem upperExp_iff : UpperExp ((3 : ℝ) / 2) ↔ GrowthUpperClaim := Iff.rfl
theorem lowerFiniteWith_iff : LowerFiniteWith (2 / (3 * Real.sqrt 8)) ↔ GrowthLowerFiniteClaim :=
  Iff.rfl
theorem lowerIntWith_iff : LowerIntWith 576 256 ↔ GrowthLowerIntClaim := Iff.rfl
theorem lowerWith_iff : LowerWith (1 / 12) ↔ GrowthLowerClaim := Iff.rfl

/-! ## Numbers -/

theorem cast_one_rpow : ((1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) = 1 := by
  rw [Nat.cast_one, Real.one_rpow]

theorem nine_rpow : ((9 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) = 27 := by
  rw [rpow_threeHalves (by positivity), show ((9 : ℕ) : ℝ) = 3 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

theorem four_rpow : (4 : ℝ) ^ ((3 : ℝ) / 2) = 8 := by
  rw [rpow_threeHalves (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

theorem mem_four : 4 ∈ OrderStages 4 := isLeast_four.1

/-! ## Upper-bound controls -/

/-- Constant `1/2` contradicts `a(1) = 1` (unconditional). -/
theorem not_upperWith_half : ¬ UpperWith (1 / 2) := by
  intro h
  obtain ⟨s, hs, hle⟩ := h 1 le_rfl
  have h1 : (1 : ℝ) ≤ s := by exact_mod_cast le_of_mem_orderStages hs
  rw [cast_one_rpow] at hle
  linarith

/-- Constant `1/4` contradicts `s ≥ 9` at `p = 9` (unconditional). -/
theorem not_upperWith_quarter : ¬ UpperWith (1 / 4) := by
  intro h
  obtain ⟨s, hs, hle⟩ := h 9 (by norm_num)
  have h9 : (9 : ℝ) ≤ s := by exact_mod_cast le_of_mem_orderStages hs
  rw [nine_rpow] at hle
  linarith

/-- Constant `13/28` (`13/28 · 27 < 13`) contradicts `a(9) = 13`. -/
theorem not_upperWith_of_nine (h9 : A187102NineClaim) : ¬ UpperWith (13 / 28) := by
  intro h
  obtain ⟨s, hs, hle⟩ := h 9 (by norm_num)
  have h13 : (13 : ℝ) ≤ s := by exact_mod_cast h9.2 hs
  rw [nine_rpow] at hle
  linarith

/-- Exponent `1/2` contradicts `p ≤ s` at `p = 202^2` (unconditional). -/
theorem not_upperExp_half : ¬ UpperExp (1 / 2) := by
  intro h
  obtain ⟨s, hs, hle⟩ := h (202 ^ 2) (by norm_num)
  have hp : ((202 ^ 2 : ℕ) : ℝ) ≤ s := by exact_mod_cast le_of_mem_orderStages hs
  rw [← Real.sqrt_eq_rpow, show ((202 ^ 2 : ℕ) : ℝ) = (202 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)] at hle
  push_cast at hp
  linarith

/-- The upper claim at `p = 9` is consistent with `a(9) = 13`: the witness 13 satisfies it. -/
theorem upper_nine_of_nine (h9 : A187102NineClaim) :
    ∃ s ∈ OrderStages 9, (s : ℝ) ≤ 201 * ((9 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) :=
  ⟨13, h9.1, by rw [nine_rpow]; norm_num⟩

theorem upper_nine_of_main (hM : MainClaim) :
    ∃ s ∈ OrderStages 9, (s : ℝ) ≤ 201 * ((9 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) :=
  ⟨13, hM, by rw [nine_rpow]; norm_num⟩

/-- The instances `1 ≤ p ≤ 9` of `GrowthUpperClaim` follow from `MainClaim` (proved in `RK9.Main`):
13 stages suffice and `13 ≤ 201 ≤ 201 p^{3/2}`. -/
theorem upper_le_nine_of_main (hM : MainClaim) (p : ℕ) (hp : 1 ≤ p) (hp9 : p ≤ 9) :
    ∃ s ∈ OrderStages p, (s : ℝ) ≤ 201 * (p : ℝ) ^ ((3 : ℝ) / 2) := by
  refine ⟨13, orderStages_anti hp9 (show 13 ∈ OrderStages 9 from hM), ?_⟩
  have h1 : (1 : ℝ) ≤ (p : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.one_le_rpow (by exact_mod_cast hp) (by norm_num)
  push_cast
  linarith

/-- `GrowthUpperClaim` and `a(9) = 13` agree: `a 9 ≤ 201 · 9^{3/2}`. -/
theorem a_nine_le (h9 : A187102NineClaim) : (a 9 : ℝ) ≤ 201 * ((9 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := by
  rw [a_nine h9, nine_rpow]
  norm_num

/-! ## Lower-bound controls -/

/-- Leading constant `6` contradicts RK4 at `p = 4` (`d = 1`, `6 - 5/4 > 4`). Unconditional. -/
theorem not_lowerFiniteWith_six : ¬ LowerFiniteWith 6 := by
  intro h
  have := h 4 4 mem_four
  have hd : halfDeg 4 = 1 := rfl
  rw [hd, Nat.cast_one, Real.one_rpow] at this
  norm_num at this

/-- `p^3 ≤ s^2` from `p ≥ 1` contradicts RK4 (`64 > 16`). Unconditional. -/
theorem not_lowerIntWith_one : ¬ LowerIntWith 1 1 := by
  intro h
  have := h 4 4 (by norm_num) mem_four
  norm_num at this

/-- "Order `p` needs more than `p` stages" contradicts RK4. Unconditional. -/
theorem not_succ_le : ¬ ∀ p s : ℕ, s ∈ OrderStages p → p + 1 ≤ s := by
  intro h
  have := h 4 4 mem_four
  omega

/-- The `p = 9` instance of the finite lower bound holds for every `s`: its right side is
`(2/(3√8)) · 8 - 5 < 0`. -/
theorem lowerFinite_nine (s : ℕ) :
    2 / (3 * Real.sqrt 8) * (halfDeg 9 : ℝ) ^ ((3 : ℝ) / 2) - 5 * (halfDeg 9 : ℝ) / 4 ≤ (s : ℝ) := by
  have hd : halfDeg 9 = 4 := rfl
  rw [hd, show ((4 : ℕ) : ℝ) = 4 by norm_num, four_rpow]
  have h2 : (2 : ℝ) ≤ Real.sqrt 8 := by
    have := Real.sqrt_le_sqrt (show (2 : ℝ) ^ 2 ≤ 8 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hpos : (0 : ℝ) < 3 * Real.sqrt 8 := by positivity
  have hq : 2 / (3 * Real.sqrt 8) ≤ 1 / 3 := by
    rw [div_le_iff₀ hpos]
    linarith
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  linarith

/-- The `p = 9` instance of `GrowthLowerClaim` holds for every `ε > 0` and every `s` in
`OrderStages 9`, in particular for `a(9) = 13`: `(1/12 - ε) · 27 < 9 ≤ s`. -/
theorem lower_nine (ε : ℝ) (hε : 0 < ε) {s : ℕ} (hs : s ∈ OrderStages 9) :
    (1 / 12 - ε) * ((9 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ (s : ℝ) := by
  have h9 : (9 : ℝ) ≤ s := by exact_mod_cast le_of_mem_orderStages hs
  rw [nine_rpow]
  linarith

/-- With the upper bound, leading constant `202` in the liminf-form lower bound is false. -/
theorem not_lowerWith_of_upper (hU : GrowthUpperClaim) : ¬ LowerWith 202 := by
  intro h
  obtain ⟨P, hP⟩ := h (1 / 2) (by norm_num)
  obtain ⟨s, hs, hle⟩ := hU (max P 1) (le_max_right _ _)
  have hl := hP (max P 1) s (le_max_left _ _) hs
  have hpos := natCast_rpow_threeHalves_pos (le_max_right P 1)
  linarith

/-- With the upper bound, the liminf is at most 201. -/
theorem liminf_le_of_upper (hU : GrowthUpperClaim) : Filter.liminf ratio Filter.atTop ≤ 201 := by
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop ratio :=
    Filter.isBoundedUnder_of_eventually_ge (Filter.Eventually.of_forall fun p =>
      (div_nonneg (Nat.cast_nonneg _) (natCast_rpow_threeHalves_nonneg p) : (0 : ℝ) ≤ ratio p))
  apply Filter.liminf_le_of_le hbdd
  intro c hc
  obtain ⟨p, hp1, hp2⟩ := (hc.and (ratio_le_of_upper hU)).exists
  exact le_trans hp1 hp2

/-- With the upper bound, the liminf form with constant 202 is false. -/
theorem not_lowerLiminf_202 (hU : GrowthUpperClaim) : ¬ ((202 : ℝ) ≤ Filter.liminf ratio Filter.atTop) :=
  fun h => by linarith [liminf_le_of_upper hU]

/-- `ThetaClaim` rules out `a(p) = O(p)`. -/
theorem theta_not_bigO_linear (h : ThetaClaim) :
    ¬ Asymptotics.IsBigO Filter.atTop (fun p : ℕ => (a p : ℝ)) (fun p : ℕ => (p : ℝ)) := by
  intro hO
  obtain ⟨c, hc⟩ := hO.bound
  obtain ⟨hL, hU⟩ := h
  obtain ⟨P, hP⟩ := hL (1 / 24) (by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hc
  set M : ℕ := max (max P N) (⌈(24 * c) ^ 2⌉₊ + 1) with hM
  have hPM : P ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hNM : N ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCM : ⌈(24 * c) ^ 2⌉₊ + 1 ≤ M := le_max_right _ _
  have hM1 : 1 ≤ M := le_trans (Nat.le_add_left 1 _) hCM
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  have hbig : (24 * c) ^ 2 < (M : ℝ) := by
    have h1 : (24 * c) ^ 2 ≤ (⌈(24 * c) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈(24 * c) ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast hCM
    push_cast at h2
    linarith
  have hsq : 24 * c < Real.sqrt M := by
    have := Real.sqrt_lt_sqrt (sq_nonneg _) hbig
    rw [Real.sqrt_sq_eq_abs] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  have hmem := a_mem (nonempty_of_upper hU M)
  have hl := hP M (a M) hPM hmem
  rw [rpow_threeHalves hMpos.le] at hl
  have hu : (a M : ℝ) ≤ c * M := by simpa using hN M hNM
  have hk : (M : ℝ) * (24 * c) < (M : ℝ) * Real.sqrt M := mul_lt_mul_of_pos_left hsq hMpos
  linarith

/-! ## Mutants of the definitions and of the equivalences -/

/-- The real power is not `x ↦ x * x`. -/
theorem not_rpow_threeHalves_sq : ¬ ∀ x : ℝ, 0 ≤ x → x ^ ((3 : ℝ) / 2) = x * x := by
  intro h
  have := h 4 (by norm_num)
  rw [four_rpow] at this
  norm_num at this

/-- Order `p` does not imply order `p + 1` (RK4). -/
theorem not_hasOrder_succ :
    ¬ ∀ (s p : ℕ) (A : Matrix (Fin s) (Fin s) ℝ) (b : Fin s → ℝ),
      HasOrder A b p → HasOrder A b (p + 1) := fun h =>
  RK9.Sanity.rk4NotOrder5 (h 4 4 rk4A rk4b RK9.Sanity.rk4Order4.2)

theorem not_isLeast_four_three : ¬ IsLeast (OrderStages 4) 3 := fun h => by
  have := le_of_mem_orderStages h.1
  omega

theorem not_isLeast_four_five : ¬ IsLeast (OrderStages 4) 5 := fun h => by
  have := h.2 mem_four
  omega

/-- Dropping the square on `201` in the natural-number form breaks the equivalence
(`s = 201`, `p = 1`). -/
theorem not_upper_le_iff_wrong :
    ¬ ∀ s p : ℕ, ((s : ℝ) ≤ 201 * (p : ℝ) ^ ((3 : ℝ) / 2) ↔ s ^ 2 ≤ 201 * p ^ 3) := by
  intro h
  have := (h 201 1).1 (by rw [cast_one_rpow]; norm_num)
  norm_num at this

end RK9Growth.Controls

#print axioms RK9Growth.Controls.upperWith_iff
#print axioms RK9Growth.Controls.lowerFiniteWith_iff
#print axioms RK9Growth.Controls.lowerIntWith_iff
#print axioms RK9Growth.Controls.lowerWith_iff
#print axioms RK9Growth.Controls.nine_rpow
#print axioms RK9Growth.Controls.not_upperWith_half
#print axioms RK9Growth.Controls.not_upperWith_quarter
#print axioms RK9Growth.Controls.not_upperWith_of_nine
#print axioms RK9Growth.Controls.not_upperExp_half
#print axioms RK9Growth.Controls.upper_nine_of_nine
#print axioms RK9Growth.Controls.upper_nine_of_main
#print axioms RK9Growth.Controls.upper_le_nine_of_main
#print axioms RK9Growth.Controls.a_nine_le
#print axioms RK9Growth.Controls.not_lowerFiniteWith_six
#print axioms RK9Growth.Controls.not_lowerIntWith_one
#print axioms RK9Growth.Controls.not_succ_le
#print axioms RK9Growth.Controls.lowerFinite_nine
#print axioms RK9Growth.Controls.lower_nine
#print axioms RK9Growth.Controls.not_lowerWith_of_upper
#print axioms RK9Growth.Controls.liminf_le_of_upper
#print axioms RK9Growth.Controls.not_lowerLiminf_202
#print axioms RK9Growth.Controls.theta_not_bigO_linear
#print axioms RK9Growth.Controls.not_rpow_threeHalves_sq
#print axioms RK9Growth.Controls.not_hasOrder_succ
#print axioms RK9Growth.Controls.not_isLeast_four_three
#print axioms RK9Growth.Controls.not_isLeast_four_five
#print axioms RK9Growth.Controls.not_upper_le_iff_wrong
#print axioms RK9Growth.Controls.upperExp_iff
#print axioms RK9Growth.Controls.cast_one_rpow
#print axioms RK9Growth.Controls.four_rpow
#print axioms RK9Growth.Controls.mem_four
