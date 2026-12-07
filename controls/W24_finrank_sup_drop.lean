import GrowLean.Local
/-! Wrong on purpose: `RK9Growth.Local.finrank_sup_le` without the `finrank S'` term. False at
N = 1, S = ⊥, S' = ⊤ (dimension 1 against 0). Same proof, then the final inequality.
Expected: omega fails on `finrank (S ⊔ S') ≤ finrank S`. -/
open Module
theorem w24 {N : ℕ} (S S' : Submodule ℝ (Fin N → ℝ)) :
    finrank ℝ ↥(S ⊔ S') ≤ finrank ℝ S := by
  have h := Submodule.finrank_add_le_finrank_add_finrank S S'
  omega
