import GrowLean.Up.Lift

/-!
# The control statements are false (glup)

Each deliberately wrong file `controls/W30` to `controls/W33` states a variant of a lemma of
`GrowLean/Up/`. The theorems below prove in the kernel that each variant is false, so the controls
test false statements, not merely broken proofs.
-/

namespace RK9Growth.Up

open RK9 RK9.RTree Polynomial

set_option linter.unusedVariables false

theorem schQ_ten : schQ 10 = 4 := by
  have h : Nat.sqrt (10 - 1) = 3 := (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm
  unfold schQ; rw [h]

theorem schS_ten : schS 10 = 1646 := by
  unfold schS schM; rw [schQ_ten]

/-- W30 is false: `schS 10 = 1646` and `1646^2 > 50^2 * 10^3`. -/
theorem not_w30 : ¬ ∀ p : ℕ, 1 ≤ p → schS p ^ 2 ≤ 50 ^ 2 * p ^ 3 := fun h => by
  have := h 10 (by norm_num)
  rw [schS_ten] at this
  norm_num at this

theorem cost_zero_two : cost 0 2 = 10 := by
  rw [cost_succ_succ (by norm_num)]
  norm_num [cost_one]

/-- W31 is false: `cost 0 2 = 10 > 4`. -/
theorem not_w31 : ¬ ∀ r D : ℕ, cost D r ≤ 2 * D + 1 * (r * r) := fun h => by
  have := h 2 0
  rw [cost_zero_two] at this
  norm_num at this

/-- W32 is false: zero stages realize nothing, and an order-1 predictor is not zero. -/
theorem not_w32 : ¬ Reach 1 0 := by
  rintro ⟨T, Y, ⟨A, -, hT⟩, hY⟩
  have hT0 : T = ⊥ := by
    rw [eq_bot_iff]
    refine hT.trans ?_
    rw [Set.range_eq_empty (gv A), Submodule.span_empty]
  have hgens : gens T ⊆ {0} := by
    rintro V ⟨v, hv, ψ, rfl⟩
    rw [hT0, Submodule.mem_bot] at hv
    subst hv
    exact Set.mem_singleton_iff.2 (funext fun t => by simp)
  have hY0 : Y = 0 := by
    have := Submodule.span_mono hgens hY.real
    rwa [Submodule.span_singleton_eq_bot.2 rfl, Submodule.mem_bot] at this
  have h := hY.agree (node []) (by rw [order_leaf]; omega)
  rw [hY0] at h
  have := congrArg (fun q => q.eval 1) h
  simp [ex, RTree.density, RTree.densityList, order_leaf, orderList_nil'] at this

theorem schQ_11025 : schQ 11025 = 105 := by
  have h : Nat.sqrt (11025 - 1) = 104 := (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm
  unfold schQ; rw [h]

theorem schS_11025 : schS 11025 = 60775365 := by
  unfold schS schM; rw [schQ_11025]

/-- W33 is false at `p = 11025 = 105^2`. -/
theorem not_w33 : ¬ ∀ p : ℕ, 1 ≤ p →
    (schS p : ℝ) ≤ 52 * ((p : ℝ) * Real.sqrt p) + 51 * p := fun h => by
  have := h 11025 (by norm_num)
  have hs : Real.sqrt ((11025 : ℕ) : ℝ) = 105 := by
    rw [show ((11025 : ℕ) : ℝ) = 105 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [hs, schS_11025] at this
  norm_num at this

end RK9Growth.Up
