import RK9Lower.Statement

/-!
# Padding: unused trailing stages keep the order

`padA k A`, `padb k b` append `k` stages with zero rows, zero columns and zero weights to an
`s`-stage tableau. The original stage weights are unchanged (`stageWeight_padA`), so every
elementary weight is unchanged (`elementaryWeight_pad`) and the padded tableau is explicit with
the same order. Consequences:

* `mem_orderStages_add`: `s ∈ OrderStages p → s + k ∈ OrderStages p`.
* `lowerClaimLe_of_lowerClaim : LowerClaim → LowerClaimLe`.
* `a187102Nine_of_main_lower : MainClaim → LowerClaim → A187102NineClaim`.
* `sInf_orderStages_nine : MainClaim → LowerClaim → sInf (OrderStages 9) = 13`.
-/

namespace RK9Lower.Pad

open RK9 RK9.RTree

noncomputable section

variable {s : ℕ}

/-- Append `k` unused stages: zero rows and zero columns. -/
def padA (k : ℕ) (A : Matrix (Fin s) (Fin s) ℝ) : Matrix (Fin (s + k)) (Fin (s + k)) ℝ :=
  fun i j => if h : i.val < s ∧ j.val < s then A ⟨i.val, h.1⟩ ⟨j.val, h.2⟩ else 0

/-- Append `k` zero weights. -/
def padb (k : ℕ) (b : Fin s → ℝ) : Fin (s + k) → ℝ :=
  fun i => if h : i.val < s then b ⟨i.val, h⟩ else 0

theorem padA_castAdd_castAdd (k : ℕ) (A : Matrix (Fin s) (Fin s) ℝ) (i j : Fin s) :
    padA k A (Fin.castAdd k i) (Fin.castAdd k j) = A i j := by
  simp [padA]

theorem padA_castAdd_natAdd (k : ℕ) (A : Matrix (Fin s) (Fin s) ℝ) (i : Fin s) (j : Fin k) :
    padA k A (Fin.castAdd k i) (Fin.natAdd s j) = 0 := by
  simp [padA]

theorem padb_castAdd (k : ℕ) (b : Fin s → ℝ) (i : Fin s) : padb k b (Fin.castAdd k i) = b i := by
  simp [padb]

theorem padb_natAdd (k : ℕ) (b : Fin s → ℝ) (i : Fin k) : padb k b (Fin.natAdd s i) = 0 := by
  simp [padb]

theorem isExplicit_padA (k : ℕ) {A : Matrix (Fin s) (Fin s) ℝ} (hA : IsExplicit A) :
    IsExplicit (padA k A) := by
  intro i j hij
  unfold padA
  split_ifs with h
  · exact hA _ _ (by rw [Fin.le_def] at hij ⊢; exact hij)
  · rfl

mutual
theorem stageWeight_padA (k : ℕ) (A : Matrix (Fin s) (Fin s) ℝ) :
    ∀ (t : RTree) (i : Fin s), stageWeight (padA k A) t (Fin.castAdd k i) = stageWeight A t i
  | .node ts, i => by
    simp only [stageWeight]
    exact stageWeightList_padA k A ts i
theorem stageWeightList_padA (k : ℕ) (A : Matrix (Fin s) (Fin s) ℝ) :
    ∀ (ts : List RTree) (i : Fin s),
      stageWeightList (padA k A) ts (Fin.castAdd k i) = stageWeightList A ts i
  | [], _ => rfl
  | t :: ts, i => by
    simp only [stageWeightList, Fin.sum_univ_add, padA_castAdd_castAdd, padA_castAdd_natAdd,
      zero_mul, Finset.sum_const_zero, add_zero, stageWeight_padA k A t]
    rw [stageWeightList_padA k A ts i]
end

theorem elementaryWeight_pad (k : ℕ) (A : Matrix (Fin s) (Fin s) ℝ) (b : Fin s → ℝ) (t : RTree) :
    elementaryWeight (padA k A) (padb k b) t = elementaryWeight A b t := by
  simp only [elementaryWeight, Fin.sum_univ_add, padb_castAdd, padb_natAdd, zero_mul,
    Finset.sum_const_zero, add_zero, stageWeight_padA]

theorem hasOrder_pad (k : ℕ) {A : Matrix (Fin s) (Fin s) ℝ} {b : Fin s → ℝ} {p : ℕ}
    (h : HasOrder A b p) : HasOrder (padA k A) (padb k b) p := by
  intro t ht
  rw [elementaryWeight_pad]
  exact h t ht

theorem mem_orderStages_add {p : ℕ} (k : ℕ) (h : s ∈ OrderStages p) :
    s + k ∈ OrderStages p := by
  obtain ⟨A, b, hA, hO⟩ := h
  exact ⟨padA k A, padb k b, isExplicit_padA k hA, hasOrder_pad k hO⟩

theorem mem_orderStages_of_le {p s t : ℕ} (hst : s ≤ t) (h : s ∈ OrderStages p) :
    t ∈ OrderStages p := by
  have h' := mem_orderStages_add (t - s) h
  rwa [Nat.add_sub_cancel' hst] at h'

theorem lowerClaimLe_of_lowerClaim (h : LowerClaim) : LowerClaimLe := by
  intro s hs A b hA hO
  obtain ⟨A', b', hA', hO'⟩ := mem_orderStages_of_le hs ⟨A, b, hA, hO⟩
  exact h A' b' hA' hO'

theorem a187102Nine_of_main_lower (hM : MainClaim) (hL : LowerClaim) : A187102NineClaim := by
  refine ⟨hM, ?_⟩
  intro s hs
  by_contra hlt
  obtain ⟨A, b, hA, hO⟩ := hs
  exact lowerClaimLe_of_lowerClaim hL s (by omega) A b hA hO

theorem sInf_orderStages_nine (hM : MainClaim) (hL : LowerClaim) : sInf (OrderStages 9) = 13 :=
  (a187102Nine_of_main_lower hM hL).csInf_eq

end

end RK9Lower.Pad

#print axioms RK9Lower.Pad.stageWeight_padA
#print axioms RK9Lower.Pad.hasOrder_pad
#print axioms RK9Lower.Pad.lowerClaimLe_of_lowerClaim
#print axioms RK9Lower.Pad.a187102Nine_of_main_lower
#print axioms RK9Lower.Pad.sInf_orderStages_nine
