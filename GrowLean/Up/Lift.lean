import GrowLean.Up.Solve
import GrowLean.Basic

/-!
# Lifts and the schedule (glup): QUAD_SHARP_PROOF.md section 4

`Reach k c`: some explicit rational `c`-stage tableau realizes a dense predictor `Y` of order `k`
(degree `≤ k`, equal to the exact flow `ex` on trees with at most `k` vertices, `Y(0) = 0`).
A lift from `k` to `n = k + r` (`1 ≤ r ≤ k`) costs `n` forcing stages plus `2 cost (n - 1) r`
solver stages, at most `5 n + 48 r²`. The schedule: lifts by `1` up to `q = ⌊√(p-1)⌋ + 1`,
then `m = (p - 1) / q` lifts by at most `q`, for a total of at most `201 p^{3/2}` stages and
`53 p^{3/2} + 51 p` stages. The endpoint weights are `Y(1)`.
-/

namespace RK9Growth.Up

open RK9 RK9.RTree Polynomial

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-- A dense predictor of order `k`, realizable in `T`. -/
structure DensePred (k : ℕ) (T : Submodule ℚ Val) (Y : RTree → ℝ[X]) : Prop where
  real : Real T Y
  deg : ∀ u, (Y u).natDegree ≤ k
  agree : Agree (k + 1) Y ex
  zero : ∀ u, (Y u).eval 0 = 0

theorem DensePred.degOrder {k : ℕ} {T : Submodule ℚ Val} {Y : RTree → ℝ[X]} (h : DensePred k T Y)
    (u : RTree) : (Y u).natDegree ≤ u.order := by
  by_cases hu : u.order < k + 1
  · rw [h.agree u hu]; exact natDegree_ex_le u
  · exact (h.deg u).trans (by omega)

/-- `c` stages reach a dense predictor of order `k`. -/
def Reach (k c : ℕ) : Prop := ∃ T Y, Ach c T ∧ DensePred k T Y

theorem reach_pad {k c c' : ℕ} (h : Reach k c) (hc : c ≤ c') : Reach k c' := by
  obtain ⟨T, Y, hA, hY⟩ := h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hc
  exact ⟨T, Y, ach_pad hA n, hY⟩

theorem reach_one : Reach 1 1 := by
  obtain ⟨T, g, hT⟩ := grow_calls (S := ⊥) 1 (fun _ => 0) (fun _ _ => Submodule.zero_mem _)
  refine ⟨T, fun t => C (hf (0 : Val) t) * qmap X, g.2 0 ach_zero, ?_, ?_, ?_, ?_⟩
  · exact real_gen (hT 0 one_pos) X
  · intro u
    simp only [qmap, Polynomial.map_X]
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  · intro t ht
    have h1 := eq_leaf_of_order_le_one (t := t) (by omega)
    subst h1
    simp [qmap, hf_node, ex, RTree.density, RTree.densityList, order_leaf, orderList_nil']
  · intro u
    simp

/-! ## The lift -/

theorem reach_lift {k c r : ℕ} (h : Reach k c) (hr : 1 ≤ r) (hrk : r ≤ k) :
    Reach (k + r) (c + (k + r) + 2 * cost (k + r - 1) r) := by
  obtain ⟨T, Y, hA, hY⟩ := h
  have hYo := hY.degOrder
  -- forcing: `hf Y` from `k + r` stages
  obtain ⟨T1, g1, hcalls⟩ := grow_calls (S := T) (k + r) (fun x => vat (x : ℝ) Y)
    (fun i _ => vat_mem hY.real i)
  have aFv : ∀ t, t.order < k + r + 1 →
      interp (k + r) (fun x => hf (vat (x : ℝ) Y)) t = hf Y t := fun t ht => by
    refine interp_eq_of_eval ?_ fun j hj => ?_
    · have := natDegree_hf_le hYo t
      omega
    · have hm := map_hf (Polynomial.evalRingHom (j : ℝ)) Y t
      simp only [coe_evalRingHom] at hm
      rw [hm]
      rfl
  -- the forcing defect
  have hFr : Real T1 (fun t => interp (k + r) (fun x => hf (vat (x : ℝ) Y)) t -
      derivative (Y t)) :=
    real_sub (real_interp hcalls) (real_derivative (real_mono g1.1 hY.real))
  have hFD : ∀ t, (interp (k + r) (fun x => hf (vat (x : ℝ) Y)) t -
      derivative (Y t)).natDegree ≤ k + r - 1 := fun t => by
    have a1 := natDegree_interp_le (k + r) (fun x => hf (vat (x : ℝ) Y)) t
    have a2 := (natDegree_derivative_le (Y t)).trans (Nat.sub_le_sub_right (hY.deg t) 1)
    exact (natDegree_sub_le _ _).trans (max_le a1 (by omega))
  have hhf : Agree (k + 1 + 1) (hf Y) (hf ex) := hf_congr hY.agree
  have hF0 : Agree (k + 1) (fun t => interp (k + r) (fun x => hf (vat (x : ℝ) Y)) t -
      derivative (Y t)) 0 := fun t ht => by
    show interp (k + r) (fun x => hf (vat (x : ℝ) Y)) t - derivative (Y t) = 0
    rw [aFv t (by omega), hhf t (by omega), hf_ex, hY.agree t ht, sub_self]
  -- the solver
  obtain ⟨T2, P, g2, hP, hPD, hP0, aP⟩ :=
    solve hYo r (real_mono g1.1 hY.real) hr (by omega) hFr hFD hF0
  have hdr : k + 1 + r = k + r + 1 := by omega
  rw [hdr] at aP
  -- the error of `Y` is the ghost of the forcing defect
  have hD0 : Agree (k + 1) (fun u => ex u - Y u) 0 := fun u hu => by
    show ex u - Y u = 0
    rw [hY.agree u hu, sub_self]
  have aD : Agree (k + r + 1) (fun u => ex u - Y u) (ghost Y (fun t =>
      interp (k + r) (fun x => hf (vat (x : ℝ) Y)) t - derivative (Y t))) :=
    ghost_unique Y _ _ fun t ht => by
      refine ⟨by rw [eval_sub, eval_zero_ex, hY.zero, sub_zero], ?_⟩
      have e1 : hf ex t = hf (fun u => Y u + (ex u - Y u)) t := by
        congr 1; funext u; ring
      have e2 := hf_add_agree Y (fun u => ex u - Y u) hD0 t (by omega)
      rw [derivative_sub, ← hf_ex, e1, e2, aFv t ht]
      ring
  have hX : qmap (X ^ (k + r + 1) : ℚ[X]) = X ^ (k + r + 1) := by simp [qmap]
  have hX1 : (X ^ (k + r + 1) : ℝ[X]) ≠ 1 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_X_pow, natDegree_one] at this
    omega
  refine ⟨T2, fun t => (Y t + P t) %ₘ qmap (X ^ (k + r + 1)) -
      C (((Y t + P t) %ₘ qmap (X ^ (k + r + 1))).eval 0),
    g2.2 _ (g1.2 c hA), ?_, ?_, ?_, ?_⟩
  · exact real_sub_const (real_modByMonic (monic_X_pow _)
      (real_add (real_mono (g1.1.trans g2.1) hY.real) hP))
  · intro t
    simp only [hX]
    refine (natDegree_sub_le _ _).trans ?_
    have := natDegree_modByMonic_lt (Y t + P t) (monic_X_pow (k + r + 1)) hX1
    rw [natDegree_X_pow] at this
    rw [natDegree_C]
    omega
  · intro t ht
    have e : Y t + P t = ex t := by
      rw [aP t ht, ← aD t ht]
      ring
    show (Y t + P t) %ₘ qmap (X ^ (k + r + 1)) -
      C (((Y t + P t) %ₘ qmap (X ^ (k + r + 1))).eval 0) = ex t
    have hdeg := natDegree_ex_le t
    rw [e, hX, (modByMonic_eq_self_iff (monic_X_pow _)).2
      (degree_lt_degree (by rw [natDegree_X_pow]; omega)), eval_zero_ex, C_0, sub_zero]
  · intro t
    simp

/-! ## The schedule -/

theorem reach_phase1 : ∀ k, 1 ≤ k → Reach k (k * (k + 1) / 2)
  | 0, h => absurd h (by omega)
  | k + 1, _ => by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; exact reach_one
    have h := reach_lift (reach_phase1 k hk) le_rfl hk
    rw [cost_one] at h
    refine reach_pad h ?_
    have e : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
    rw [e]
    omega

theorem reach_phase2 {p q c0 : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) (h0 : Reach q c0) :
    ∀ j, Reach (min p (q + j * q)) (c0 + j * (5 * p + 48 * (q * q)))
  | 0 => by
    rw [zero_mul, add_zero, zero_mul, add_zero, min_eq_right hqp]
    exact h0
  | j + 1 => by
    have ih := reach_phase2 hq hqp h0 j
    rw [add_mul, one_mul, add_mul, one_mul]
    by_cases hk : p ≤ q + j * q
    · rw [min_eq_left hk] at ih
      rw [min_eq_left (by omega)]
      exact reach_pad ih (by omega)
    rw [min_eq_right (by omega)] at ih
    obtain ⟨r, hr⟩ : ∃ r, r = min q (p - (q + j * q)) := ⟨_, rfl⟩
    have hr1 : 1 ≤ r := by omega
    have hrq : r ≤ q := by omega
    have hl := reach_lift ih hr1 (by omega)
    have hc := cost_le r (q + j * q + r - 1)
    have e : q + j * q + r = min p (q + (j * q + q)) := by omega
    rw [e] at hl hc
    have hrr : r * r ≤ q * q := Nat.mul_le_mul hrq hrq
    have hn : min p (q + (j * q + q)) ≤ p := min_le_left _ _
    refine reach_pad hl ?_
    omega

/-- The schedule parameters. -/
def schQ (p : ℕ) : ℕ := Nat.sqrt (p - 1) + 1

def schM (p : ℕ) : ℕ := (p - 1) / schQ p

def schS (p : ℕ) : ℕ := schQ p * (schQ p + 1) / 2 + schM p * (5 * p + 48 * (schQ p * schQ p))

theorem reach_sch {p : ℕ} (hp : 1 ≤ p) : Reach p (schS p) := by
  have hq : 1 ≤ schQ p := by unfold schQ; omega
  have hqp : schQ p ≤ p := by
    have := Nat.sqrt_le_self (p - 1)
    unfold schQ; omega
  have h := reach_phase2 hq hqp (reach_phase1 (schQ p) hq) (schM p)
  have hcover : p ≤ schQ p + schM p * schQ p := by
    have := Nat.lt_div_mul_add (a := p - 1) hq
    unfold schM; omega
  rwa [min_eq_left hcover] at h

/-- Facts about `q` and `m`: `q² ≤ 3p`, `m q ≤ p - 1`, `m² ≤ p`. -/
theorem sch_facts {p : ℕ} (hp : 1 ≤ p) :
    schQ p * schQ p ≤ 3 * p ∧ schM p * schQ p ≤ p ∧ schM p * schM p ≤ p ∧
      (schQ p - 1) * (schQ p - 1) ≤ p := by
  have ha := Nat.sqrt_le' (p - 1)
  have hb := Nat.lt_succ_sqrt' (p - 1)
  have hq : 1 ≤ schQ p := by unfold schQ; omega
  have hmq : schM p * schQ p ≤ p - 1 := Nat.div_mul_le_self _ _
  set a := Nat.sqrt (p - 1)
  have hqa : schQ p = a + 1 := rfl
  have h1 : schQ p * schQ p ≤ 3 * p := by
    rw [hqa]
    have h5 : a ≤ a * a := Nat.le_mul_self a
    have h6 : a * a ≤ p - 1 := by rw [← sq]; exact ha
    have e : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by ring
    omega
  have hm_lt : schM p < schQ p := by
    by_contra hc
    push_neg at hc
    have : schQ p * schQ p ≤ schM p * schQ p := Nat.mul_le_mul_right _ hc
    have hb' : p - 1 < schQ p * schQ p := by rw [hqa, ← sq]; exact hb
    omega
  have h3 : schM p * schM p ≤ p := by
    have : schM p * schM p ≤ schM p * schQ p := Nat.mul_le_mul_left _ hm_lt.le
    omega
  refine ⟨h1, by omega, h3, ?_⟩
  rw [hqa, Nat.add_sub_cancel, ← sq]
  omega

theorem schS_le {p : ℕ} (hp : 1 ≤ p) : schS p ≤ 3 * p + 5 * p * schM p + 48 * p * schQ p := by
  obtain ⟨h1, h2, -, -⟩ := sch_facts hp
  have hq : 1 ≤ schQ p := by unfold schQ; omega
  have e1 : schQ p * (schQ p + 1) / 2 ≤ schQ p * schQ p := by
    apply Nat.div_le_of_le_mul
    nlinarith
  have e2 : schM p * (48 * (schQ p * schQ p)) ≤ 48 * p * schQ p := by
    have : schM p * schQ p * schQ p ≤ p * schQ p := Nat.mul_le_mul_right _ h2
    nlinarith
  unfold schS
  nlinarith

theorem schS_sq_le {p : ℕ} (hp : 1 ≤ p) : schS p ^ 2 ≤ 201 ^ 2 * p ^ 3 := by
  obtain ⟨h1, h2, h3, -⟩ := sch_facts hp
  have hq : 1 ≤ schQ p := by unfold schQ; omega
  have hm : schM p ≤ p := by nlinarith
  have hs : schS p ≤ p * (3 + 149 * schM p) := by
    have e1 : schQ p * (schQ p + 1) / 2 ≤ schQ p * schQ p := by
      apply Nat.div_le_of_le_mul
      nlinarith
    have e2 : schM p * (5 * p + 48 * (schQ p * schQ p)) ≤ schM p * (149 * p) :=
      Nat.mul_le_mul_left _ (by omega)
    unfold schS
    nlinarith
  have hk : (3 + 149 * schM p) ^ 2 ≤ 201 ^ 2 * p := by nlinarith
  calc schS p ^ 2 ≤ (p * (3 + 149 * schM p)) ^ 2 := Nat.pow_le_pow_left hs 2
    _ = p ^ 2 * (3 + 149 * schM p) ^ 2 := by ring
    _ ≤ p ^ 2 * (201 ^ 2 * p) := Nat.mul_le_mul_left _ hk
    _ = 201 ^ 2 * p ^ 3 := by ring

/-! ## The upper bounds -/

theorem rational_of_reach {p c : ℕ} (h : Reach p c) :
    ∃ (A : Matrix (Fin c) (Fin c) ℚ) (β : Fin c → ℚ),
      IsExplicit (A.map (fun x : ℚ => (x : ℝ))) ∧
        HasOrder (A.map (fun x : ℚ => (x : ℝ))) (fun i => (β i : ℝ)) p := by
  obtain ⟨T, Y, hA, hY⟩ := h
  refine hasOrder_of_ach hA (eval_mem hY.real (1 : ℚ)) fun t ht => ?_
  show (Y t).eval ((1 : ℚ) : ℝ) = _
  rw [Rat.cast_one, hY.agree t (by omega), eval_one_ex]

theorem growthUpperRational : GrowthUpperRationalClaim := fun p hp =>
  ⟨schS p, (Basic.upper_le_iff _ _).2 (schS_sq_le hp), rational_of_reach (reach_sch hp)⟩

theorem growthUpper : GrowthUpperClaim := Basic.upper_of_upperRational growthUpperRational

theorem schS_le_real {p : ℕ} (hp : 1 ≤ p) :
    (schS p : ℝ) ≤ 53 * ((p : ℝ) * Real.sqrt p) + 51 * p := by
  obtain ⟨-, -, h3, h4⟩ := sch_facts hp
  have hs := schS_le hp
  have hq : 1 ≤ schQ p := by unfold schQ; omega
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hsq : Real.sqrt (p : ℝ) ^ 2 = p := Real.sq_sqrt hp0
  have hsq0 : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
  -- `m ≤ √p` and `q - 1 ≤ √p`
  have hm : (schM p : ℝ) ≤ Real.sqrt p := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg (schM p))]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by nlinarith : schM p ^ 2 ≤ p))
  have hq' : (schQ p : ℝ) ≤ Real.sqrt p + 1 := by
    have : ((schQ p - 1 : ℕ) : ℝ) ≤ Real.sqrt p := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg (schQ p - 1))]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by nlinarith : (schQ p - 1) ^ 2 ≤ p))
    rw [Nat.cast_sub hq, Nat.cast_one] at this
    linarith
  have hs' : (schS p : ℝ) ≤ 3 * p + 5 * p * schM p + 48 * p * schQ p := by exact_mod_cast hs
  have e1 : (p : ℝ) * schM p ≤ p * Real.sqrt p := mul_le_mul_of_nonneg_left hm hp0
  have e2 : (p : ℝ) * schQ p ≤ p * (Real.sqrt p + 1) := mul_le_mul_of_nonneg_left hq' hp0
  nlinarith

theorem growthUpperAsym : GrowthUpperAsymClaim := by
  intro ε hε
  refine ⟨⌈(51 / ε) ^ 2⌉₊ + 1, fun p hP => ?_⟩
  have hp : 1 ≤ p := by omega
  obtain ⟨A, β, hA, hO⟩ := rational_of_reach (reach_sch hp)
  refine ⟨schS p, ⟨_, _, hA, hO⟩, ?_⟩
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  rw [Basic.rpow_threeHalves hp0]
  have hbig : 51 / ε ≤ Real.sqrt p := by
    rw [← Real.sqrt_sq (div_nonneg (by norm_num) hε.le)]
    apply Real.sqrt_le_sqrt
    have h1 := Nat.le_ceil ((51 / ε) ^ 2)
    have h2 : ((⌈(51 / ε) ^ 2⌉₊ : ℕ) : ℝ) ≤ p := by exact_mod_cast (by omega : ⌈(51 / ε) ^ 2⌉₊ ≤ p)
    linarith
  have h51 : 51 ≤ ε * Real.sqrt p := by
    rw [div_le_iff₀ hε] at hbig
    linarith
  have h51p : 51 * (p : ℝ) ≤ ε * ((p : ℝ) * Real.sqrt p) := by nlinarith
  have := schS_le_real hp
  nlinarith

end RK9Growth.Up
