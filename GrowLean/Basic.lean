import GrowLean.Statement
import RK9Lower.Pad

/-!
# Basic facts about `OrderStages p` and `a p` for every order `p`

Axiom check: every theorem below is followed by `#print axioms` at the end of the file; the
build log must show only `propext`, `Classical.choice` and `Quot.sound`.

* `rpow_threeHalves`: `x ^ (3/2 : ℝ) = x * √x` for `x ≥ 0`, so the real power in the claims is the
  usual one.
* `hasOrder_mono`, `orderStages_anti`: order `q` implies order `p ≤ q`.
* `mem_orderStages_of_le` (from `RK9Lower.Pad`): more stages never hurt.
* `le_of_mem_orderStages`: an explicit `s`-stage method of order `p` has `s ≥ p` (the tall tree
  with `s + 1` vertices has elementary weight `b A^s 1 = 0`).
* `orderStages_zero`: every `s` lies in `OrderStages 0` (no tree has 0 vertices), so `a 0 = 0`.
* facts about `a`, and the links between the claims: `upper_iff_upperNat`,
  `upper_of_upperRational`, `nonempty_of_upper`, `lowerLiminf_of_upper_lower`,
  `thetaAsymptotics_of_theta`, `fullV1_of_full`, `theta_of_full`.
-/

namespace RK9Growth.Basic

open RK9 RK9.RTree RK9Lower RK9Growth

/-! ## The power 3/2 -/

theorem rpow_threeHalves {x : ℝ} (hx : 0 ≤ x) : x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rcases hx.eq_or_lt with h | h
  · subst h
    rw [Real.zero_rpow (by norm_num)]
    simp
  · rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add h, Real.rpow_one,
      Real.sqrt_eq_rpow]

theorem natCast_rpow_threeHalves_nonneg (p : ℕ) : 0 ≤ (p : ℝ) ^ ((3 : ℝ) / 2) :=
  Real.rpow_nonneg (Nat.cast_nonneg p) _

theorem natCast_rpow_threeHalves_pos {p : ℕ} (hp : 1 ≤ p) : 0 < (p : ℝ) ^ ((3 : ℝ) / 2) :=
  Real.rpow_pos_of_pos (by exact_mod_cast hp) _

/-! ## Monotonicity -/

theorem hasOrder_mono {s p q : ℕ} {A : Matrix (Fin s) (Fin s) ℝ} {b : Fin s → ℝ} (hpq : p ≤ q)
    (h : HasOrder A b q) : HasOrder A b p :=
  fun t ht => h t (le_trans ht hpq)

theorem orderStages_anti {p q : ℕ} (hpq : p ≤ q) : OrderStages q ⊆ OrderStages p := by
  rintro s ⟨A, b, hA, hO⟩
  exact ⟨A, b, hA, hasOrder_mono hpq hO⟩

theorem mem_orderStages_of_le {p s t : ℕ} (hst : s ≤ t) (h : s ∈ OrderStages p) :
    t ∈ OrderStages p :=
  RK9Lower.Pad.mem_orderStages_of_le hst h

/-! ## At least `p` stages: the tall tree -/

/-- The tall tree (a path) with `n + 1` vertices. -/
def tall : ℕ → RTree
  | 0 => .node []
  | n + 1 => .node [tall n]

theorem order_tall : ∀ n, (tall n).order = n + 1
  | 0 => by simp [tall, RTree.order, RTree.orderList]
  | n + 1 => by
    have ih := order_tall n
    simp only [tall, RTree.order, RTree.orderList]
    omega

theorem density_tall_pos : ∀ n, 0 < (tall n).density
  | 0 => by simp [tall, RTree.density, RTree.densityList, RTree.orderList]
  | n + 1 => by
    have ih := density_tall_pos n
    have e : (tall (n + 1)).density = ((tall n).order + 1) * (tall n).density := by
      simp [tall, RTree.density, RTree.densityList, RTree.orderList]
    rw [e]
    exact Nat.mul_pos (Nat.succ_pos _) ih

/-- For an explicit tableau, stage `i` sees nothing of the tall tree with `n + 1` vertices when
`i < n` (0-based): `Φ_i(tall n) = (A^n 1)_i = 0`. -/
theorem stageWeight_tall_eq_zero {s : ℕ} {A : Matrix (Fin s) (Fin s) ℝ} (hA : IsExplicit A) :
    ∀ (n : ℕ) (i : Fin s), i.val < n → stageWeight A (tall n) i = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    simp only [tall, stageWeight, stageWeightList, mul_one]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hij : i ≤ j
    · rw [hA i j hij, zero_mul]
    · have hji : j.val < i.val := not_le.mp hij
      rw [stageWeight_tall_eq_zero hA n j (by omega), mul_zero]

/-- An explicit real `s`-stage method of order `p` has at least `p` stages. -/
theorem le_of_mem_orderStages {p s : ℕ} (h : s ∈ OrderStages p) : p ≤ s := by
  obtain ⟨A, b, hA, hO⟩ := h
  by_contra hlt
  have ht := hO (tall s) (by rw [order_tall]; omega)
  have hz : elementaryWeight A b (tall s) = 0 := by
    unfold elementaryWeight
    exact Finset.sum_eq_zero fun i _ => by rw [stageWeight_tall_eq_zero hA s i i.isLt, mul_zero]
  have hd : (0 : ℝ) < ((tall s).density : ℝ) := by exact_mod_cast density_tall_pos s
  rw [hz] at ht
  have : (0 : ℝ) < 1 / ((tall s).density : ℝ) := one_div_pos.mpr hd
  linarith

theorem zero_not_mem_orderStages {p : ℕ} (hp : 1 ≤ p) : 0 ∉ OrderStages p := fun h => by
  have := le_of_mem_orderStages h
  omega

/-- Order 0 asks nothing: every tree has at least one vertex. -/
theorem orderStages_zero (s : ℕ) : s ∈ OrderStages 0 := by
  refine ⟨0, 0, fun i j _ => Matrix.zero_apply i j, fun t ht => absurd ht ?_⟩
  cases t with
  | node ts => simp [RTree.order]

/-! ## The function `a` -/

theorem a_le {p s : ℕ} (h : s ∈ OrderStages p) : a p ≤ s := Nat.sInf_le h

theorem a_mem {p : ℕ} (h : (OrderStages p).Nonempty) : a p ∈ OrderStages p := Nat.sInf_mem h

theorem isLeast_a {p : ℕ} (h : (OrderStages p).Nonempty) : IsLeast (OrderStages p) (a p) :=
  ⟨a_mem h, fun _ hs => a_le hs⟩

theorem a_eq_of_isLeast {p n : ℕ} (h : IsLeast (OrderStages p) n) : a p = n := h.csInf_eq

theorem le_a {p : ℕ} (h : (OrderStages p).Nonempty) : p ≤ a p :=
  le_of_mem_orderStages (a_mem h)

theorem a_zero : a 0 = 0 := Nat.eq_zero_of_le_zero (a_le (orderStages_zero 0))

theorem a_mono (hne : OrderStagesNonemptyClaim) : Monotone a := fun _ q hpq =>
  a_le (orderStages_anti hpq (a_mem (hne q)))

theorem a187102Nine_iff : A187102NineClaim ↔ IsLeast (OrderStages 9) 13 := Iff.rfl

theorem a_nine (h : A187102NineClaim) : a 9 = 13 := a_eq_of_isLeast h

/-! ## Links between the claims -/

theorem upper_le_iff (s p : ℕ) :
    (s : ℝ) ≤ 201 * (p : ℝ) ^ ((3 : ℝ) / 2) ↔ s ^ 2 ≤ 201 ^ 2 * p ^ 3 := by
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  rw [rpow_threeHalves hp]
  have hR : (0 : ℝ) ≤ 201 * ((p : ℝ) * Real.sqrt p) := by positivity
  have e : (201 * ((p : ℝ) * Real.sqrt p)) ^ 2 = 201 ^ 2 * (p : ℝ) ^ 3 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hp]
    ring
  rw [← sq_le_sq₀ (Nat.cast_nonneg s) hR, e]
  norm_cast

theorem upper_iff_upperNat : GrowthUpperClaim ↔ GrowthUpperNatClaim := by
  constructor
  · intro h p hp
    obtain ⟨s, hs, hle⟩ := h p hp
    exact ⟨s, hs, (upper_le_iff s p).1 hle⟩
  · intro h p hp
    obtain ⟨s, hs, hle⟩ := h p hp
    exact ⟨s, hs, (upper_le_iff s p).2 hle⟩

theorem upper_of_upperRational (h : GrowthUpperRationalClaim) : GrowthUpperClaim := by
  intro p hp
  obtain ⟨s, hle, A, b, hA, hO⟩ := h p hp
  exact ⟨s, ⟨_, _, hA, hO⟩, hle⟩

theorem nonempty_of_upper (h : GrowthUpperClaim) : OrderStagesNonemptyClaim := by
  intro p
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact ⟨0, orderStages_zero 0⟩
  · obtain ⟨s, hs, -⟩ := h p hp
    exact ⟨s, hs⟩

theorem a_le_of_upper (h : GrowthUpperClaim) {p : ℕ} (hp : 1 ≤ p) :
    (a p : ℝ) ≤ 201 * (p : ℝ) ^ ((3 : ℝ) / 2) := by
  obtain ⟨s, hs, hle⟩ := h p hp
  exact le_trans (by exact_mod_cast a_le hs) hle

/-- The sequence whose liminf `GrowthLowerLiminfClaim` bounds. -/
noncomputable def ratio (p : ℕ) : ℝ := (a p : ℝ) / (p : ℝ) ^ ((3 : ℝ) / 2)

theorem lowerLiminf_iff : GrowthLowerLiminfClaim ↔ (1 : ℝ) / 12 ≤ Filter.liminf ratio Filter.atTop :=
  Iff.rfl

theorem ratio_le_of_upper (hU : GrowthUpperClaim) : ∀ᶠ p in Filter.atTop, ratio p ≤ 201 := by
  filter_upwards [Filter.eventually_ge_atTop 1] with p hp
  unfold ratio
  rw [div_le_iff₀ (natCast_rpow_threeHalves_pos hp)]
  exact a_le_of_upper hU hp

theorem lowerLiminf_of_upper_lower (hU : GrowthUpperClaim) (hL : GrowthLowerClaim) :
    GrowthLowerLiminfClaim := by
  rw [lowerLiminf_iff]
  have hcob : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop ratio :=
    Filter.isCoboundedUnder_ge_of_eventually_le Filter.atTop (ratio_le_of_upper hU)
  apply le_of_forall_sub_le
  intro ε hε
  apply Filter.le_liminf_of_le hcob
  obtain ⟨P, hP⟩ := hL ε hε
  filter_upwards [Filter.eventually_ge_atTop (max P 1)] with p hp
  have hp1 : 1 ≤ p := le_trans (le_max_right _ _) hp
  have hmem := a_mem (nonempty_of_upper hU p)
  have := hP p (a p) (le_trans (le_max_left _ _) hp) hmem
  unfold ratio
  rw [le_div_iff₀ (natCast_rpow_threeHalves_pos hp1)]
  exact this

theorem thetaAsymptotics_of_theta (h : ThetaClaim) : ThetaAsymptoticsClaim := by
  obtain ⟨hL, hU⟩ := h
  refine Asymptotics.IsBigO.antisymm (Asymptotics.IsBigO.of_bound 201 ?_)
    (Asymptotics.IsBigO.of_bound 24 ?_)
  · filter_upwards [Filter.eventually_ge_atTop 1] with p hp
    show ‖(a p : ℝ)‖ ≤ 201 * ‖(p : ℝ) ^ ((3 : ℝ) / 2)‖
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (natCast_rpow_threeHalves_nonneg p)]
    exact a_le_of_upper hU hp
  · obtain ⟨P, hP⟩ := hL (1 / 24) (by norm_num)
    filter_upwards [Filter.eventually_ge_atTop (max P 1)] with p hp
    have hmem := a_mem (nonempty_of_upper hU p)
    have := hP p (a p) (le_trans (le_max_left _ _) hp) hmem
    show ‖(p : ℝ) ^ ((3 : ℝ) / 2)‖ ≤ 24 * ‖(a p : ℝ)‖
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (natCast_rpow_threeHalves_nonneg p)]
    linarith

/-- The bundle of 2026-12-05 implies the bundle frozen on 2026-12-04 (review glR, F1). -/
theorem fullV1_of_full (h : GrowthFullClaim) : GrowthFullClaimV1 :=
  ⟨h.1, h.2.1, h.2.2.1, upper_of_upperRational h.2.2.2.1⟩

theorem theta_of_full (h : GrowthFullClaim) : ThetaClaim :=
  ⟨h.2.2.1, upper_of_upperRational h.2.2.2.1⟩

end RK9Growth.Basic

#print axioms RK9Growth.Basic.rpow_threeHalves
#print axioms RK9Growth.Basic.hasOrder_mono
#print axioms RK9Growth.Basic.orderStages_anti
#print axioms RK9Growth.Basic.stageWeight_tall_eq_zero
#print axioms RK9Growth.Basic.le_of_mem_orderStages
#print axioms RK9Growth.Basic.zero_not_mem_orderStages
#print axioms RK9Growth.Basic.orderStages_zero
#print axioms RK9Growth.Basic.a_mem
#print axioms RK9Growth.Basic.le_a
#print axioms RK9Growth.Basic.a_zero
#print axioms RK9Growth.Basic.a_mono
#print axioms RK9Growth.Basic.a_nine
#print axioms RK9Growth.Basic.upper_le_iff
#print axioms RK9Growth.Basic.upper_iff_upperNat
#print axioms RK9Growth.Basic.upper_of_upperRational
#print axioms RK9Growth.Basic.nonempty_of_upper
#print axioms RK9Growth.Basic.a_le_of_upper
#print axioms RK9Growth.Basic.lowerLiminf_of_upper_lower
#print axioms RK9Growth.Basic.thetaAsymptotics_of_theta
#print axioms RK9Growth.Basic.natCast_rpow_threeHalves_nonneg
#print axioms RK9Growth.Basic.natCast_rpow_threeHalves_pos
#print axioms RK9Growth.Basic.mem_orderStages_of_le
#print axioms RK9Growth.Basic.order_tall
#print axioms RK9Growth.Basic.density_tall_pos
#print axioms RK9Growth.Basic.a_le
#print axioms RK9Growth.Basic.isLeast_a
#print axioms RK9Growth.Basic.a_eq_of_isLeast
#print axioms RK9Growth.Basic.a187102Nine_iff
#print axioms RK9Growth.Basic.lowerLiminf_iff
#print axioms RK9Growth.Basic.ratio_le_of_upper
#print axioms RK9Growth.Basic.fullV1_of_full
#print axioms RK9Growth.Basic.theta_of_full
