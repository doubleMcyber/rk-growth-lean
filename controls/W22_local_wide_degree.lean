import GrowLean.Pivot
/-! Wrong on purpose: `RK9Growth.Pivot.local_theorem` with `2 j + 1 ≤ p + 26` in place of
`2 j + 1 ≤ p`. False for explicit Euler (s = 1, A = 0, b = 1, p = 1): `dim D_m ≤ 1` and `D_m`
grows with `m`, so `g_12 + g_13 ≤ 1` where `g_j = dim D_{j+1} - dim D_j` (Lean `defSp A (j+2)`
against `defSp A (j+1)`). If `g_12 = 0` the claim at `j = 12` reads `13 ≤ 12`; otherwise
`g_13 = 0` and the claim at `j = 13` reads `14 ≤ 12`. Both `j` satisfy `2 j + 1 ≤ 27`. Same proof.
Expected: omega fails on `2 j + 1 ≤ p` at the separation step. -/
namespace RK9Growth.Pivot
open Polynomial Module Matrix RK9 RK9Lower RK9Growth.Profiles

theorem w22_local_wide {s p j : ℕ} {A : Matrix (Fin s) (Fin s) ℝ} {b : Fin s → ℝ}
    (hexp : IsExplicit A) (hA : HasOrder A b p) (hj : 2 * j + 1 ≤ p + 26) :
    j + 1 ≤ 4 * (2 * (finrank ℝ (defSp A (j + 2)) - finrank ℝ (defSp A (j + 1))) + 3) *
      (finrank ℝ (defSp A (j + 2)) - finrank ℝ (defSp A (j + 1)) + 1) := by
  have hUW : defSp A (j + 1) ≤ defSp A (j + 2) := defSp_mono A (by omega)
  have hdim : finrank ℝ ((defSp A (j + 2)).map (Lam (defSp A (j + 1)))) ≤
      finrank ℝ (defSp A (j + 2)) - finrank ℝ (defSp A (j + 1)) := by
    have h1 := Commutator.finrank_map_add_inf_ker (Lam (defSp A (j + 1))) (defSp A (j + 2))
    have h2 : finrank ℝ (defSp A (j + 1)) ≤
        finrank ℝ ↥(defSp A (j + 2) ⊓ LinearMap.ker (Lam (defSp A (j + 1)))) := by
      apply Submodule.finrank_mono
      rw [ker_Lam]
      exact le_inf hUW le_rfl
    omega
  have hinj : ∀ f ∈ degreeLT ℝ (j + 1), (Lam (defSp A (j + 1)) ∘ₗ evN A) f = 0 → f = 0 := by
    intro f hf h0
    have hmem : evN A f ∈ defSp A (j + 1) := by
      rw [← ker_Lam (defSp A (j + 1))]
      exact h0
    exact separation A hA (by omega) hf hmem
  have hX : ∀ f ∈ degreeLT ℝ (j + 1),
      (Lam (defSp A (j + 1)) ∘ₗ evN A) (X * f) -
        (fun i => nodes A i * (Lam (defSp A (j + 1)) ∘ₗ evN A) f i) ∈
      (defSp A (j + 2)).map (Lam (defSp A (j + 1))) := by
    intro f _
    refine ⟨fun i => nodes A i * (evN A f - Lam (defSp A (j + 1)) (evN A f)) i,
      defSp_C_mem A (sub_Lam_mem (defSp A (j + 1)) (evN A f)), ?_⟩
    have e1 : evN A (X * f) = fun i => nodes A i * evN A f i := by
      funext i
      simp [evN_apply]
    have e2 : (fun i => nodes A i * (evN A f - Lam (defSp A (j + 1)) (evN A f)) i) =
        (fun i => nodes A i * evN A f i) -
          (fun i => nodes A i * Lam (defSp A (j + 1)) (evN A f) i) := by
      funext i
      simp [mul_sub]
    rw [e2, map_sub, Lam_of_mem_Y _ (coordSp_mul _ (Lam_mem_Y _ _)), LinearMap.comp_apply, e1]
    rfl
  have hJ : ∀ f ∈ degreeLT ℝ (j + 1),
      (Lam (defSp A (j + 1)) ∘ₗ evN A) (J f) -
        B0 (defSp A (j + 1)) A *ᵥ (Lam (defSp A (j + 1)) ∘ₗ evN A) f ∈
      (defSp A (j + 2)).map (Lam (defSp A (j + 1))) := by
    intro f hf
    refine ⟨(evN A (J f) - A *ᵥ evN A f) + A *ᵥ (evN A f - Lam (defSp A (j + 1)) (evN A f)),
      Submodule.add_mem _ (defSp_J_mem A hf) (defSp_A_mem A (sub_Lam_mem _ _)), ?_⟩
    rw [B0_mulVec, Matrix.mulVec_sub, map_add, map_sub, map_sub, LinearMap.comp_apply,
      LinearMap.comp_apply]
    abel
  have hc := select (Lam (defSp A (j + 1)) ∘ₗ evN A) hinj (nodes A) (B0 (defSp A (j + 1)) A)
    (B0_lower _ A hexp) _ _ hdim hdim hX hJ
  have hb := bound_of_coordsP hc
  exact hb.trans (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) le_rfl)

end RK9Growth.Pivot
