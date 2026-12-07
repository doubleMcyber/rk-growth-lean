import GrowLean.Up.Recover

/-!
# The recursive solver (glup): QUAD_SHARP_PROOF.md section 4

`solve` returns `ghost Y F` on trees with fewer than `d + r` vertices, for realizable `F` of degree
`≤ D` vanishing below `d`, at a cost of `2 * cost D r` stages. For `r ≥ 2` it compresses `F` to
`G` of degree `≤ r²` with the same anchor values of the ghost, solves `G` in two halves of
precision `r / 2` and `r - r / 2`, and recovers `ghost Y F` from the anchors by `dense_recovery`.
`cost D r ≤ 2 D + 24 r²`.
-/

namespace RK9Growth.Up

open RK9 RK9.RTree Polynomial

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-! ## Cost -/

/-- Oracle pairs used by `solve` at degree `D` and precision `r` (stages are twice this). -/
def cost (D r : ℕ) : ℕ :=
  if h : r ≤ 1 then 0 else
    cost (r * r) (r / 2) + (r * r + r / 2 + r) + cost (2 * r * r) (r - r / 2) +
      (D + r) / r * (2 * r - 1)
termination_by r
decreasing_by all_goals omega

theorem cost_one (D : ℕ) : cost D 1 = 0 := by
  rw [cost, dif_pos le_rfl]

theorem cost_succ_succ {D r : ℕ} (h : ¬ r ≤ 1) : cost D r =
    cost (r * r) (r / 2) + (r * r + r / 2 + r) + cost (2 * r * r) (r - r / 2) +
      (D + r) / r * (2 * r - 1) := by
  rw [cost, dif_neg h]

theorem div_mul_two_le (D r : ℕ) : (D + r) / r * (2 * r - 1) ≤ 2 * (D + r) := by
  calc (D + r) / r * (2 * r - 1) ≤ (D + r) / r * (2 * r) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * ((D + r) / r * r) := by ring
    _ ≤ 2 * (D + r) := by have := Nat.div_mul_le_self (D + r) r; omega

theorem cost_le (r : ℕ) : ∀ D, cost D r ≤ 2 * D + 24 * (r * r) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro D
  by_cases h : r ≤ 1
  · rw [cost, dif_pos h]; omega
  rw [cost_succ_succ h]
  have h1 := ih (r / 2) (by omega) (r * r)
  have h2 := ih (r - r / 2) (by omega) (2 * r * r)
  have h3 := div_mul_two_le D r
  have hrbc : r = r / 2 + (r - r / 2) := by omega
  have hbc : r / 2 ≤ r - r / 2 := by omega
  have hcb : r - r / 2 ≤ r / 2 + 1 := by omega
  have hb1 : 1 ≤ r / 2 := by omega
  generalize r - r / 2 = c at *
  generalize r / 2 = b at *
  subst hrbc
  have p1 : b * b ≤ b * c := Nat.mul_le_mul_left b hbc
  have p2 : c * c ≤ c * (b + 1) := Nat.mul_le_mul_left c hcb
  have p3 : c ≤ b * c := Nat.le_mul_of_pos_left c hb1
  nlinarith [p1, p2, p3, h1, h2, h3]

/-! ## Compression -/

theorem natDegree_iterate_derivative_le' (k : ℕ) (p : ℝ[X]) :
    (derivative^[k] p).natDegree ≤ p.natDegree := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (ih _).trans ((natDegree_derivative_le p).trans (Nat.sub_le _ _))

theorem iterate_derivative_zero' (k : ℕ) : derivative^[k] (0 : ℝ[X]) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, derivative_zero, ih]

/-- The compression `G = D^r (J^r F mod L^r)`. -/
noncomputable def comp (r : ℕ) (F : RTree → ℝ[X]) : RTree → ℝ[X] :=
  fun t => derivative^[r] (J^[r] (F t) %ₘ qmap (nodeL ℚ r ^ r))

theorem real_comp {S : Submodule ℚ Val} {F : RTree → ℝ[X]} (r : ℕ) (hF : Real S F) :
    Real S (comp r F) :=
  real_iterate_derivative r (real_modByMonic ((nodeL_monic r).pow r) (real_iterate_J r hF))

theorem natDegree_comp_le {r : ℕ} (hr : 1 ≤ r) (F : RTree → ℝ[X]) (t : RTree) :
    (comp r F t).natDegree ≤ r * r := by
  refine (natDegree_iterate_derivative_le' r _).trans ?_
  rw [qmap_nodeL_pow]
  have hne : nodeL ℝ r ^ r ≠ 1 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_pow, natDegree_nodeL, natDegree_one] at this
    have : 1 ≤ r * r := Nat.mul_le_mul hr hr
    omega
  have := natDegree_modByMonic_lt (J^[r] (F t)) ((nodeL_monic r).pow r) hne
  rw [natDegree_pow, natDegree_nodeL] at this
  omega

theorem comp_agree_zero {r d : ℕ} {F : RTree → ℝ[X]} (hF0 : Agree d F 0) : Agree d (comp r F) 0 :=
  fun t ht => by
    show derivative^[r] (J^[r] (F t) %ₘ _) = 0
    rw [hF0 t ht]
    show derivative^[r] (J^[r] (0 : ℝ[X]) %ₘ _) = 0
    rw [iterate_J_zero, zero_modByMonic, iterate_derivative_zero']

theorem mom_sub_comp {r a : ℕ} (hr : 1 ≤ r) (ha : a < r) (F : RTree → ℝ[X]) (t : RTree) :
    Mom (a : ℝ) r (F t - comp r F t) := by
  apply mom_of_dvd
  have hM : (nodeL ℝ r ^ r).Monic := (nodeL_monic r).pow r
  have hdiv := modByMonic_add_div (J^[r] (F t)) (nodeL ℝ r ^ r)
  have hX : X ^ r ∣ J^[r] (F t) %ₘ nodeL ℝ r ^ r := by
    have e : J^[r] (F t) %ₘ nodeL ℝ r ^ r =
        J^[r] (F t) - nodeL ℝ r ^ r * (J^[r] (F t) /ₘ nodeL ℝ r ^ r) := by
      linear_combination hdiv
    rw [e]
    exact dvd_sub (X_pow_dvd_iterate_J r _)
      (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (X_dvd_nodeL hr) r) _)
  rw [iterate_J_sub, comp, qmap_nodeL_pow, iterate_J_iterate_derivative r _ hX]
  have e : J^[r] (F t) - J^[r] (F t) %ₘ nodeL ℝ r ^ r =
      nodeL ℝ r ^ r * (J^[r] (F t) /ₘ nodeL ℝ r ^ r) := by
    linear_combination -hdiv
  rw [e]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (X_sub_C_dvd_nodeL ha) r) _

/-! ## The solver -/

theorem solve {Y : RTree → ℝ[X]} (hY : ∀ u, (Y u).natDegree ≤ u.order) (r : ℕ) :
    ∀ {S : Submodule ℚ Val} {F : RTree → ℝ[X]} {D d : ℕ}, Real S Y → 1 ≤ r → r ≤ d + 1 →
      Real S F → (∀ t, (F t).natDegree ≤ D) → Agree d F 0 →
      ∃ T P, Grow S T (2 * cost D r) ∧ Real T P ∧ (∀ t, (P t).natDegree ≤ D + r) ∧
        (∀ t, (P t).eval 0 = 0) ∧ Agree (d + r) P (ghost Y F) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro S F D d hYr hr hrd hFr hFD hF0
  by_cases h1 : r ≤ 1
  · have hr1 : r = 1 := by omega
    subst hr1
    rw [cost_one]
    have hP0 : Agree d (fun t => J (F t)) 0 := fun u hu => by
      show J (F u) = 0
      rw [hF0 u hu]
      exact J_zero
    refine ⟨S, fun t => J (F t), grow_refl S, real_J hFr,
      fun t => natDegree_J_le_of (hFD t), fun t => eval_zero_J _,
      ghost_unique Y F _ fun t ht => ⟨eval_zero_J _, ?_⟩⟩
    have h0 := lin_agree_zero (a := Y) hP0 t ht
    rw [derivative_J, h0]
    simp
  -- r ≥ 2
  have hr2 : 2 ≤ r := by omega
  have hrr : 2 * r ≤ r * r := Nat.mul_le_mul_right r hr2
  -- compression
  have hGr := real_comp r hFr
  have hGD := natDegree_comp_le hr F
  have hG0 : Agree d (comp r F) 0 := comp_agree_zero hF0
  -- first half
  obtain ⟨T1, U, g1, hU, hUD, hU0e, aU⟩ :=
    ih (r / 2) (by omega) hYr (by omega) (by omega) hGr hGD hG0
  have hU0 : Agree d U 0 := fun t ht => by
    rw [aU t (by omega)]; exact ghost_agree_zero Y hG0 t ht
  -- the product `lin Y U`
  obtain ⟨T2, Pu, g2, hPu, hPuD, aPu⟩ :=
    prod_step (real_mono g1.1 hYr) hY hU hUD hU0 hr hrd
  -- the residual
  have hRr : Real T2 (fun t => comp r F t + Pu t - derivative (U t)) :=
    real_sub (real_add (real_mono (g1.1.trans g2.1) hGr) hPu) (real_derivative (real_mono g2.1 hU))
  have hRD : ∀ t, (comp r F t + Pu t - derivative (U t)).natDegree ≤ 2 * r * r := fun t => by
    have a1 := hGD t
    have a2 := hPuD t
    have a3 := (natDegree_derivative_le (U t)).trans (Nat.sub_le_sub_right (hUD t) 1)
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
    all_goals
      rw [show 2 * r * r = r * r + r * r by ring]
      omega
  have hR0 : Agree (d + r / 2) (fun t => comp r F t + Pu t - derivative (U t)) 0 := fun t ht => by
    show comp r F t + Pu t - derivative (U t) = 0
    have e1 := (lin_congr (Agree.refl _ Y) aU) t (by omega)
    rw [aU t ht, derivative_ghost, aPu t (by omega), e1]
    ring
  -- second half
  obtain ⟨T3, V, g3, hV, hVD, hV0e, aV⟩ :=
    ih (r - r / 2) (by omega) (real_mono (g1.1.trans g2.1) hYr) (by omega) (by omega) hRr hRD hR0
  have hdr : d + r / 2 + (r - r / 2) = d + r := by omega
  rw [hdr] at aV
  -- `U + V` is the ghost of `comp r F`
  have aW : Agree (d + r) (fun t => U t + V t) (ghost Y (comp r F)) :=
    ghost_unique Y _ _ fun t ht => by
      refine ⟨by rw [eval_add, hU0e, hV0e, add_zero], ?_⟩
      have e1 := (lin_congr (Agree.refl _ Y) aV) t (by omega)
      have e2 := lin_add Y U V t
      rw [derivative_add, aV t ht, derivative_ghost, ← e1, aPu t (by omega), e2]
      ring
  -- the anchor values of `ghost Y F`
  have hW : ∀ t, t.order < d + r → ∀ a < r,
      ((fun t => U t + V t) t).eval (a : ℝ) = (ghost Y F t).eval (a : ℝ) := fun t ht a ha => by
    have hE0 : Agree d (fun u => F u - comp r F u) 0 := fun u hu => by
      show F u - comp r F u = 0
      rw [hF0 u hu, comp_agree_zero hF0 u hu]; simp
    have h0 := eval_ghost_anchor hY hE0 (fun u => mom_sub_comp hr ha F u) ht
    rw [ghost_sub, eval_sub, sub_eq_zero] at h0
    rw [aW t ht, h0]
  -- recovery
  have g123 := grow_trans (grow_trans g1 g2) g3
  obtain ⟨T4, P, g4, hP, hPD, hP0, aP⟩ :=
    dense_recovery (S := T3) (D := D) (real_mono g123.1 hYr) hY hr hrd (real_mono g123.1 hFr) hFD
      hF0 (real_add (real_mono (g2.1.trans g3.1) hU) hV) hW
  refine ⟨T4, P, grow_pad (grow_trans g123 g4) ?_, hP, hPD, hP0, aP⟩
  rw [cost_succ_succ h1]
  omega

end RK9Growth.Up
