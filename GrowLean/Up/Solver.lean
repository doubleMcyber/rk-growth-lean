import GrowLean.Up.Real

/-!
# The linear solver (glup): QUAD_SHARP_PROOF.md sections 1 to 3

Throughout, `Y` is a dense predictor with `natDegree (Y u) ≤ |u|`.

* `prod_step` (section 1, the product `𝒫`): from a realizable `V` of degree `≤ e` vanishing on
  trees with fewer than `d` vertices, `e + w` oracle pairs at the sites `0, ..., e + w - 1` and
  interpolation give `lin Y V` on trees with fewer than `d + w` vertices; `2 (e + w)` stages.
* `anchor` (section 2): if `E` vanishes below `d` and every `E t` has `r` vanishing moments at
  `a`, then `ghost Y E` vanishes at `a` on trees with fewer than `d + r` vertices.
-/

namespace RK9Growth.Up

open RK9 RK9.RTree Polynomial

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-- The value of a dense value at time `x`. -/
noncomputable def vat (x : ℝ) (V : RTree → ℝ[X]) : Val := fun t => (V t).eval x

theorem vat_mem {S : Submodule ℚ Val} {V : RTree → ℝ[X]} (hV : Real S V) (j : ℕ) :
    vat (j : ℝ) V ∈ S :=
  eval_mem_nat hV j

theorem interp_eq_of_eval {m : ℕ} {w : ℕ → Val} {t : RTree} {P : ℝ[X]} (hP : P.natDegree < m)
    (h : ∀ j < m, w j t = P.eval (j : ℝ)) : interp m w t = P := by
  refine eq_of_eval_nodes (m := m) ?_ hP fun j hj => ?_
  · have := natDegree_interp_le m w t
    omega
  · rw [eval_interp hj, h j hj]

/-! ## The product `𝒫` -/

theorem natDegree_lin_lt {Y V : RTree → ℝ[X]} (hY : ∀ u, (Y u).natDegree ≤ u.order) {e d w : ℕ}
    (hVe : ∀ t, (V t).natDegree ≤ e) (hV0 : Agree d V 0) (hw1 : 1 ≤ w) {t : RTree}
    (ht : t.order < d + w) : (lin Y V t).natDegree < e + w := by
  cases t with
  | node ts =>
    rw [order_node'] at ht
    have := natDegree_linL_le (Y := Y) (V := V) (E := e) (us := ts) hV0 (fun u _ => hY u)
      (fun u _ => (hVe u).trans (Nat.le_add_right _ _))
    rw [lin_node]
    omega

theorem prod_step {S : Submodule ℚ Val} {Y V : RTree → ℝ[X]} (hYr : Real S Y)
    (hY : ∀ u, (Y u).natDegree ≤ u.order) {e d w : ℕ} (hVr : Real S V)
    (hVe : ∀ t, (V t).natDegree ≤ e) (hV0 : Agree d V 0) (hw1 : 1 ≤ w) (hw : w ≤ d + 1) :
    ∃ T Pu, Grow S T (2 * (e + w)) ∧ Real T Pu ∧ (∀ t, (Pu t).natDegree ≤ e + w - 1) ∧
      Agree (d + w) Pu (lin Y V) := by
  obtain ⟨T1, hT1, h1⟩ := grow_calls (S := S) (e + w)
    (fun i => fun u => vat (i : ℝ) Y u + vat (i : ℝ) V u)
    (fun i _ => S.add_mem (vat_mem hYr i) (vat_mem hVr i))
  obtain ⟨T2, hT2, h2⟩ := grow_calls (S := T1) (e + w) (fun i => vat (i : ℝ) Y)
    (fun i _ => hT1.1 (vat_mem hYr i))
  refine ⟨T2, interp (e + w) (fun i => hf (fun u => vat (i : ℝ) Y u + vat (i : ℝ) V u) -
    hf (vat (i : ℝ) Y)), ?_, ?_, ?_, ?_⟩
  · rw [two_mul]; exact grow_trans hT1 hT2
  · exact real_interp fun i hi => T2.sub_mem (hT2.1 (h1 i hi)) (h2 i hi)
  · intro t; exact natDegree_interp_le _ _ _
  · intro t ht
    refine interp_eq_of_eval (natDegree_lin_lt hY hVe hV0 hw1 ht) fun j hj => ?_
    have hVj : Agree d (vat (j : ℝ) V) 0 := fun u hu => by simp [vat, hV0 u hu]
    have hadd := hf_add_agree (vat (j : ℝ) Y) (vat (j : ℝ) V) hVj t (by omega)
    show hf (R := ℝ) _ t - hf (R := ℝ) _ t = _
    rw [hadd, add_sub_cancel_left]
    have hm := map_lin (Polynomial.evalRingHom (j : ℝ)) Y V t
    simp only [coe_evalRingHom] at hm
    rw [hm]
    rfl

/-! ## Anchors -/

theorem anchor_list {Y Q : RTree → ℝ[X]} (hY : ∀ u, (Y u).natDegree ≤ u.order) {a : ℝ} {M : ℕ}
    (hQ0 : ∀ u, (Q u).eval 0 = 0) :
    ∀ (us : List RTree) (k : ℕ),
      (∀ u ∈ us, u.order < M → Mom a (M - u.order) (derivative (Q u))) →
        k + orderList us + 1 ≤ M → Mom a k (linL Y Q us)
  | [], k, _, _ => by rw [linL_nil]; exact mom_zero_right a k
  | u :: us, k, h, hk => by
    rw [linL_cons]
    rw [orderList_cons'] at hk
    refine mom_add ?_ ?_
    · rw [mul_comm]
      refine mom_mul_of_deriv (e := orderList us) (hQ0 u) ?_
        (natDegree_prod_le_orderList fun w _ => hY w)
      exact mom_anti (by omega) (h u (List.mem_cons_self ..) (by omega))
    · refine mom_mul_low (e := u.order) ?_ (hY u)
      exact anchor_list hY hQ0 us (k + u.order)
        (fun w hw => h w (List.mem_cons_of_mem _ hw)) (by omega)

theorem anchor {Y E : RTree → ℝ[X]} (hY : ∀ u, (Y u).natDegree ≤ u.order) {a : ℝ} {d r : ℕ}
    (hE0 : Agree d E 0) (hEr : ∀ t, Mom a r (E t)) :
    ∀ t : RTree, t.order < d + r → Mom a (d + r - t.order) (derivative (ghost Y E t)) := by
  intro t
  induction t using tree_ind with
  | h ts ih =>
    intro ht
    rw [derivative_ghost, lin_node]
    refine mom_add ?_ ?_
    · by_cases hd : (node ts).order < d
      · rw [hE0 _ hd]; exact mom_zero_right a _
      · exact mom_anti (by omega) (hEr _)
    · rw [order_node'] at ht ⊢
      exact anchor_list hY (eval_zero_ghost Y E) ts _ (fun u hu hu' => ih u hu hu') (by omega)

theorem eval_ghost_anchor {Y E : RTree → ℝ[X]} (hY : ∀ u, (Y u).natDegree ≤ u.order) {a : ℝ}
    {d r : ℕ} (hE0 : Agree d E 0) (hEr : ∀ t, Mom a r (E t)) {t : RTree} (ht : t.order < d + r) :
    (ghost Y E t).eval a = 0 := by
  have h := anchor hY hE0 hEr t ht 1 (by rw [natDegree_one]; omega)
  rwa [one_mul, J_derivative_of_eval_zero (eval_zero_ghost Y E t)] at h

end RK9Growth.Up
