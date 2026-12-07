import GrowLean.Up.Solver

/-!
# DenseRecovery (glup): QUAD_SHARP_PROOF.md section 3

`Z = ghost Y F` is recovered on trees with fewer than `d + r` vertices from its values at the
anchors `0, ..., r - 1`, digit by digit in base `L = ∏_{a<r} (X - a)`:
`q_0 = Z`, `q_{i+1} = q_i /ₘ L`, `K_i = q_i %ₘ L`, `Z = Sp j + L^j q_j` with `Sp j = Σ_{i<j} L^i K_i`.
The defect `E_j = F + lin Y (Sp (j+1)) - (Sp (j+1))'` equals
`L^j ((j+1) L' q_{j+1} + L (q_{j+1}' - lin Y q_{j+1}))`, so `K_{j+1}` is the interpolant of
`(E_j /ₘ L^j)(a) / ((j+1) L'(a))`. Each digit costs one product `𝒫`, `2 (2r - 1)` stages.
-/

namespace RK9Growth.Up

open RK9 RK9.RTree Polynomial

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-! ## Digits in base `L` -/

section Digits

variable (L : ℝ[X]) (Z : RTree → ℝ[X])

noncomputable def qd : ℕ → RTree → ℝ[X]
  | 0 => Z
  | i + 1 => fun t => qd i t /ₘ L

noncomputable def Kd (i : ℕ) (t : RTree) : ℝ[X] := qd L Z i t %ₘ L

noncomputable def Sp : ℕ → RTree → ℝ[X]
  | 0 => fun _ => 0
  | j + 1 => fun t => Sp j t + L ^ j * Kd L Z j t

theorem qd_zero : qd L Z 0 = Z := rfl

theorem qd_succ (i : ℕ) (t : RTree) : qd L Z (i + 1) t = qd L Z i t /ₘ L := rfl

theorem Sp_zero (t : RTree) : Sp L Z 0 t = 0 := rfl

theorem Sp_succ (j : ℕ) (t : RTree) : Sp L Z (j + 1) t = Sp L Z j t + L ^ j * Kd L Z j t := rfl

theorem Z_eq_Sp (j : ℕ) (t : RTree) : Z t = Sp L Z j t + L ^ j * qd L Z j t := by
  induction j with
  | zero => simp [Sp_zero, qd_zero]
  | succ j ih =>
    rw [ih, Sp_succ, qd_succ, Kd]
    have h := modByMonic_add_div (qd L Z j t) L
    rw [pow_succ]
    linear_combination (-(L ^ j)) * h

theorem Sp_eq_sub (j : ℕ) : Sp L Z j = fun t => Z t - L ^ j * qd L Z j t := by
  funext t
  rw [Z_eq_Sp L Z j t]
  ring

variable {L Z}

theorem qd_eq_zero_of {t : RTree} (h : Z t = 0) : ∀ i, qd L Z i t = 0
  | 0 => h
  | i + 1 => by rw [qd_succ, qd_eq_zero_of h i, zero_divByMonic]

theorem Kd_eq_zero_of {t : RTree} (h : Z t = 0) (i : ℕ) : Kd L Z i t = 0 := by
  rw [Kd, qd_eq_zero_of h i, zero_modByMonic]

theorem eval_Kd {a : ℝ} (ha : L.eval a = 0) (i : ℕ) (t : RTree) :
    (Kd L Z i t).eval a = (qd L Z i t).eval a := by
  have h := modByMonic_add_div (qd L Z i t) L
  conv_rhs => rw [← h]
  rw [eval_add, eval_mul, ha, zero_mul, add_zero, Kd]

theorem natDegree_Kd_lt (hL : L.Monic) (hL1 : L ≠ 1) (i : ℕ) (t : RTree) :
    (Kd L Z i t).natDegree < L.natDegree :=
  natDegree_modByMonic_lt _ hL hL1

theorem natDegree_qd_le (hL : L.Monic) (t : RTree) :
    ∀ i, (qd L Z i t).natDegree ≤ (Z t).natDegree - i * L.natDegree
  | 0 => by simp [qd_zero]
  | i + 1 => by
    rw [qd_succ, natDegree_divByMonic _ hL]
    have := natDegree_qd_le hL t i
    rw [Nat.succ_mul]
    omega

theorem qd_eq_zero_of_natDegree (hL : L.Monic) {t : RTree} {J : ℕ}
    (h : (Z t).natDegree < (J + 1) * L.natDegree) : qd L Z (J + 1) t = 0 := by
  rw [qd_succ, divByMonic_eq_zero_iff hL]
  rcases Nat.eq_zero_or_pos L.natDegree with h0 | h0
  · rw [h0, mul_zero] at h; omega
  apply degree_lt_degree
  have := natDegree_qd_le (Z := Z) hL t J
  rw [Nat.succ_mul] at h
  omega

/-- The defect identity. -/
theorem defect_eq {Y F : RTree → ℝ[X]} (hZ : ∀ t, derivative (Z t) = F t + lin Y Z t) (j : ℕ)
    (t : RTree) :
    F t + lin Y (Sp L Z (j + 1)) t - derivative (Sp L Z (j + 1) t) =
      L ^ j * (C ((j : ℝ) + 1) * derivative L * qd L Z (j + 1) t +
        L * (derivative (qd L Z (j + 1) t) - lin Y (qd L Z (j + 1)) t)) := by
  rw [Sp_eq_sub L Z (j + 1), lin_sub, lin_mul]
  simp only
  rw [derivative_sub, hZ t, derivative_mul, derivative_pow]
  push_cast
  rw [pow_succ]
  ring

end Digits

/-! ## The recovery loop -/

theorem interp_agree {m M : ℕ} {w : ℕ → Val} {K : RTree → ℝ[X]} (hK : ∀ t, (K t).natDegree < m)
    (h : ∀ t, t.order < M → ∀ j < m, w j t = (K t).eval (j : ℝ)) : Agree M (interp m w) K :=
  fun t ht => interp_eq_of_eval (hK t) (h t ht)

theorem qmap_nodeL_pow (r j : ℕ) : qmap (nodeL ℚ r ^ j) = nodeL ℝ r ^ j := by
  simp only [qmap, Polynomial.map_pow, map_nodeL]

theorem cast_eval_derivative_nodeL (r a : ℕ) :
    (((derivative (nodeL ℚ r)).eval (a : ℚ) : ℚ) : ℝ) = (derivative (nodeL ℝ r)).eval (a : ℝ) := by
  have h := eval_qmap (derivative (nodeL ℚ r)) (a : ℚ)
  rw [Rat.cast_natCast] at h
  rw [← h]
  congr 1
  show Polynomial.map _ (derivative _) = _
  rw [← derivative_map, map_nodeL]

theorem nodeL_ne_one {r : ℕ} (hr : 1 ≤ r) : nodeL ℝ r ≠ 1 := by
  intro h
  have := congrArg natDegree h
  rw [natDegree_nodeL, natDegree_one] at this
  omega

/-- The loop invariant after digit `j`: `Sacc ≈ Sp (j+1)`, `Macc ≈ lin Y (Sp j)`, `Ul ≈ K_j`. -/
theorem dr_inv {S : Submodule ℚ Val} {Y F W : RTree → ℝ[X]} (hYr : Real S Y)
    (hY : ∀ u, (Y u).natDegree ≤ u.order) {r d : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d + 1)
    (hFr : Real S F) (hF0 : Agree d F 0) (hWr : Real S W)
    (hW : ∀ t, t.order < d + r → ∀ a < r, (W t).eval (a : ℝ) = (ghost Y F t).eval (a : ℝ)) :
    ∀ j : ℕ, ∃ T Sacc Macc Ul, Grow S T (2 * (j * (2 * r - 1))) ∧ Real T Sacc ∧ Real T Macc ∧
      Real T Ul ∧ (∀ t, (Ul t).natDegree ≤ r - 1) ∧
      Agree (d + r) Sacc (Sp (nodeL ℝ r) (ghost Y F) (j + 1)) ∧
      Agree (d + r) Macc (lin Y (Sp (nodeL ℝ r) (ghost Y F) j)) ∧
      Agree (d + r) Ul (Kd (nodeL ℝ r) (ghost Y F) j) := by
  have hL : (nodeL ℝ r).Monic := nodeL_monic r
  have hL1 : nodeL ℝ r ≠ 1 := nodeL_ne_one hr
  have hLQ : (nodeL ℚ r).Monic := nodeL_monic r
  have hKdeg : ∀ i t, (Kd (nodeL ℝ r) (ghost Y F) i t).natDegree < r := fun i t => by
    have := natDegree_Kd_lt (Z := ghost Y F) hL hL1 i t
    rwa [natDegree_nodeL] at this
  intro j
  induction j with
  | zero =>
    have hU : Agree (d + r) (interp r fun a => vat (a : ℝ) W) (Kd (nodeL ℝ r) (ghost Y F) 0) :=
      interp_agree (hKdeg 0) fun t ht a ha => by
        rw [eval_Kd (eval_nodeL ha), qd_zero]
        exact hW t ht a ha
    refine ⟨S, interp r fun a => vat (a : ℝ) W, 0, interp r fun a => vat (a : ℝ) W,
      by simpa using grow_refl S, real_interp fun i _ => vat_mem hWr i, real_zero,
      real_interp fun i _ => vat_mem hWr i, fun t => natDegree_interp_le _ _ _, ?_, ?_, hU⟩
    · intro t ht
      rw [Sp_succ, Sp_zero, pow_zero, one_mul, zero_add]
      exact hU t ht
    · intro t _
      cases t with
      | node ts =>
        rw [lin_node, linL_eq_zero _ _ (fun u _ => Sp_zero _ _ u)]
        rfl
  | succ j ih =>
    obtain ⟨T, Sacc, Macc, Ul, hG, hS, hM, hU, hUdeg, aS, aM, aU⟩ := ih
    have hU0 : Agree d Ul 0 := fun t ht => by
      rw [aU t (by omega), Kd_eq_zero_of (ghost_agree_zero Y hF0 t ht)]
      rfl
    obtain ⟨T1, Pu, h1, hPu, -, aPu⟩ :=
      prod_step (real_mono hG.1 hYr) hY hU hUdeg hU0 hr hrd
    have hT : S ≤ T1 := hG.1.trans h1.1
    -- the new product accumulator
    have hM' : Real T1 (fun t => Macc t + qmap (nodeL ℚ r ^ j) * Pu t) :=
      real_add (real_mono h1.1 hM) (real_qmap_mul _ hPu)
    have aM' : Agree (d + r) (fun t => Macc t + qmap (nodeL ℚ r ^ j) * Pu t)
        (lin Y (Sp (nodeL ℝ r) (ghost Y F) (j + 1))) := fun t ht => by
      have e1 : lin Y (Sp (nodeL ℝ r) (ghost Y F) (j + 1)) t =
          lin Y (Sp (nodeL ℝ r) (ghost Y F) j) t +
            nodeL ℝ r ^ j * lin Y (Kd (nodeL ℝ r) (ghost Y F) j) t := by
        rw [show Sp (nodeL ℝ r) (ghost Y F) (j + 1) = fun u => Sp (nodeL ℝ r) (ghost Y F) j u +
          nodeL ℝ r ^ j * Kd (nodeL ℝ r) (ghost Y F) j u from rfl, lin_add, lin_mul]
      have e2 := (lin_congr (Agree.refl (d + r) Y) aU) t (by omega)
      show Macc t + qmap (nodeL ℚ r ^ j) * Pu t = _
      rw [aM t ht, e1, aPu t ht, e2, qmap_nodeL_pow]
    -- the defect
    have hE : Real T1 (fun t => (F t + (Macc t + qmap (nodeL ℚ r ^ j) * Pu t)) -
        derivative (Sacc t)) :=
      real_sub (real_add (real_mono hT hFr) hM') (real_derivative (real_mono h1.1 hS))
    have aE : ∀ t, t.order < d + r → (F t + (Macc t + qmap (nodeL ℚ r ^ j) * Pu t)) -
        derivative (Sacc t) = nodeL ℝ r ^ j *
          (C ((j : ℝ) + 1) * derivative (nodeL ℝ r) * qd (nodeL ℝ r) (ghost Y F) (j + 1) t +
            nodeL ℝ r * (derivative (qd (nodeL ℝ r) (ghost Y F) (j + 1) t) -
              lin Y (qd (nodeL ℝ r) (ghost Y F) (j + 1)) t)) := fun t ht => by
      have h := aM' t ht
      simp only at h
      rw [h, aS t ht]
      exact defect_eq (derivative_ghost Y F) j t
    -- the next digit
    let c : ℕ → ℚ := fun a => 1 / (((j : ℚ) + 1) * (derivative (nodeL ℚ r)).eval (a : ℚ))
    let Uw : ℕ → Val := fun a => c a • vat (a : ℝ) (fun t =>
      ((F t + (Macc t + qmap (nodeL ℚ r ^ j) * Pu t)) - derivative (Sacc t)) /ₘ
        qmap (nodeL ℚ r ^ j))
    have hUw : ∀ a < r, Uw a ∈ T1 := fun a _ =>
      T1.smul_mem (c a) (vat_mem (real_divByMonic (hLQ.pow j) hE) a)
    have aU' : Agree (d + r) (interp r Uw) (Kd (nodeL ℝ r) (ghost Y F) (j + 1)) :=
      interp_agree (hKdeg (j + 1)) fun t ht a ha => by
        rw [eval_Kd (eval_nodeL ha)]
        show ((c a : ℚ) : ℝ) * ((_ /ₘ qmap (nodeL ℚ r ^ j)).eval (a : ℝ)) = _
        rw [aE t ht, qmap_nodeL_pow, mul_divByMonic_cancel_left _ (hL.pow j)]
        have hd := eval_derivative_nodeL_ne (K := ℝ) ha
        have hc : ((c a : ℚ) : ℝ) = 1 / (((j : ℝ) + 1) * (derivative (nodeL ℝ r)).eval (a : ℝ)) := by
          simp only [c]
          push_cast
          rw [cast_eval_derivative_nodeL]
        rw [hc]
        simp only [eval_add, eval_mul, eval_C, eval_nodeL ha, zero_mul, add_zero]
        have hj : (j : ℝ) + 1 ≠ 0 := by positivity
        field_simp
    refine ⟨T1, fun t => Sacc t + qmap (nodeL ℚ r ^ (j + 1)) * interp r Uw t,
      fun t => Macc t + qmap (nodeL ℚ r ^ j) * Pu t, interp r Uw, ?_,
      real_add (real_mono h1.1 hS) (real_qmap_mul _ (real_interp hUw)), hM', real_interp hUw,
      fun t => natDegree_interp_le _ _ _, ?_, aM', aU'⟩
    · refine grow_pad (grow_trans hG h1) ?_
      rw [add_mul, one_mul]
      omega
    · intro t ht
      show Sacc t + qmap (nodeL ℚ r ^ (j + 1)) * interp r Uw t = Sp _ _ (j + 1) t + _
      rw [aS t ht, aU' t ht, qmap_nodeL_pow]

/-- DenseRecovery: from realizable anchor values of `ghost Y F`, `ghost Y F` itself. -/
theorem dense_recovery {S : Submodule ℚ Val} {Y F W : RTree → ℝ[X]} (hYr : Real S Y)
    (hY : ∀ u, (Y u).natDegree ≤ u.order) {r d D : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d + 1)
    (hFr : Real S F) (hFD : ∀ t, (F t).natDegree ≤ D) (hF0 : Agree d F 0) (hWr : Real S W)
    (hW : ∀ t, t.order < d + r → ∀ a < r, (W t).eval (a : ℝ) = (ghost Y F t).eval (a : ℝ)) :
    ∃ T P, Grow S T (2 * ((D + r) / r * (2 * r - 1))) ∧ Real T P ∧
      (∀ t, (P t).natDegree ≤ D + r) ∧ (∀ t, (P t).eval 0 = 0) ∧
      Agree (d + r) P (ghost Y F) := by
  obtain ⟨T, Sacc, -, -, hG, hS, -, -, -, aS, -, -⟩ :=
    dr_inv hYr hY hr hrd hFr hF0 hWr hW ((D + r) / r)
  have hX : qmap (X ^ (D + r + 1) : ℚ[X]) = X ^ (D + r + 1) := by simp [qmap]
  have hX1 : (X ^ (D + r + 1) : ℝ[X]) ≠ 1 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_X_pow, natDegree_one] at this
    omega
  have key : D + r < ((D + r) / r + 1) * r := by
    rw [add_mul, one_mul]; exact Nat.lt_div_mul_add (by omega)
  refine ⟨T, fun t => Sacc t %ₘ qmap (X ^ (D + r + 1)) -
    C ((Sacc t %ₘ qmap (X ^ (D + r + 1))).eval 0), hG,
    real_sub_const (real_modByMonic (monic_X_pow _) hS), ?_, ?_, ?_⟩
  · intro t
    simp only [hX]
    refine (natDegree_sub_le _ _).trans ?_
    have := natDegree_modByMonic_lt (Sacc t) (monic_X_pow (D + r + 1)) hX1
    rw [natDegree_X_pow] at this
    rw [natDegree_C]
    omega
  · intro t
    simp
  · intro t ht
    have hdeg := natDegree_ghost_le hY hFD hF0 t
    have e := Z_eq_Sp (nodeL ℝ r) (ghost Y F) ((D + r) / r + 1) t
    rw [qd_eq_zero_of_natDegree (nodeL_monic r) (by rw [natDegree_nodeL]; omega), mul_zero,
      add_zero] at e
    have hZt : Sacc t = ghost Y F t := by rw [aS t ht, e]
    show Sacc t %ₘ qmap (X ^ (D + r + 1)) - C ((Sacc t %ₘ qmap (X ^ (D + r + 1))).eval 0) = _
    rw [hZt, hX, (modByMonic_eq_self_iff (monic_X_pow _)).2
      (degree_lt_degree (by rw [natDegree_X_pow]; omega)), eval_zero_ghost, C_0, sub_zero]

end RK9Growth.Up
