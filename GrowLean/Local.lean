import Mathlib
import GrowLean.Profiles

/-!
# L3: from polynomial coordinates to the hypotheses of the commutator lemma

Setting (ARCHITECTURE.md, L3). `P = degreeLT ℝ N` is the space of polynomials of degree below
`N`. `E : ℝ[X] → ℝ^N` is linear and injective on `P`, so it identifies `P` with `ℝ^N`. In these
coordinates multiplication by `z` agrees with a diagonal matrix `x` up to a space `SA`, and the
integration operator `J` agrees with a strictly lower triangular matrix `B` up to a space `SB`.

Let `T` be the matrix of differentiation in these coordinates. Then
* `R = 1 - B T` has rank at most `dim SB + 1`, since `J (f') = f - f(0)`;
* every row vector `α` equals `(α B) T + α R`, which gives the block bound of the commutator
  lemma for any space closed under `α ↦ α B`;
* `1 + x T - T x` has rank at most `2 dim SA + 2`, since `(z f)' - z f' = f`.
-/

namespace RK9Growth.Local

open Polynomial Module Matrix RK9Growth.Profiles

/-! ## Polynomial facts -/

theorem finrank_degreeLT (N : ℕ) : finrank ℝ (degreeLT ℝ N) = N := by
  rw [(degreeLTEquiv ℝ N).finrank_eq, Module.finrank_fin_fun]

theorem coeff_eq_zero_of_mem {n m : ℕ} {f : ℝ[X]} (hf : f ∈ degreeLT ℝ n) (hm : n ≤ m) :
    f.coeff m = 0 :=
  (degree_lt_iff_coeff_zero f n).1 (mem_degreeLT.1 hf) m hm

theorem mem_of_coeff {n : ℕ} {f : ℝ[X]} (h : ∀ m, n ≤ m → f.coeff m = 0) :
    f ∈ degreeLT ℝ n :=
  mem_degreeLT.2 ((degree_lt_iff_coeff_zero f n).2 h)

theorem derivative_mem {n : ℕ} {f : ℝ[X]} (hf : f ∈ degreeLT ℝ n) :
    derivative f ∈ degreeLT ℝ n :=
  mem_of_coeff fun m hm => by
    rw [coeff_derivative, coeff_eq_zero_of_mem hf (by omega), zero_mul]

theorem X_mul_derivative_mem {n : ℕ} {f : ℝ[X]} (hf : f ∈ degreeLT ℝ n) :
    X * derivative f ∈ degreeLT ℝ n :=
  mem_of_coeff fun m hm => by
    cases m with
    | zero => simp
    | succ k => rw [coeff_X_mul, coeff_derivative, coeff_eq_zero_of_mem hf (by omega), zero_mul]

theorem truncX_mem {N : ℕ} {f : ℝ[X]} (hf : f ∈ degreeLT ℝ N) :
    X * f - C (f.coeff (N - 1)) * X ^ N ∈ degreeLT ℝ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : f = 0 := by
      ext m
      rw [coeff_eq_zero_of_mem hf (Nat.zero_le m), coeff_zero]
    simp [this]
  refine mem_of_coeff fun m hm => ?_
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [coeff_sub, coeff_X_mul, coeff_C_mul_X_pow]
  by_cases hk : k + 1 = N
  · rw [if_pos hk, show k = N - 1 by omega, sub_self]
  · rw [if_neg hk, coeff_eq_zero_of_mem hf (by omega), sub_zero]

theorem derivative_truncX (f : ℝ[X]) (a : ℝ) (N : ℕ) :
    derivative (X * f - C a * X ^ N) = f + X * derivative f - C (a * N) * X ^ (N - 1) := by
  rw [derivative_sub, derivative_mul, derivative_X, one_mul, derivative_C_mul_X_pow]

/-! ## The inverse of `E` on `P` -/

section Inverse

variable {N : ℕ} (E : ℝ[X] →ₗ[ℝ] (Fin N → ℝ))

/-- `E` restricted to `degreeLT ℝ N`. -/
noncomputable def Er : degreeLT ℝ N →ₗ[ℝ] (Fin N → ℝ) := E.comp (degreeLT ℝ N).subtype

theorem Er_bij (hinj : ∀ f ∈ degreeLT ℝ N, E f = 0 → f = 0) : Function.Bijective (Er E) := by
  have hi : Function.Injective (Er E) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    exact Subtype.ext (hinj f f.2 hf)
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_degreeLT, Module.finrank_fin_fun])).1 hi⟩

variable (hinj : ∀ f ∈ degreeLT ℝ N, E f = 0 → f = 0)

/-- The inverse of `E` on `P`, as a map into `ℝ[X]`. -/
noncomputable def Einv : (Fin N → ℝ) →ₗ[ℝ] ℝ[X] :=
  (degreeLT ℝ N).subtype.comp (LinearEquiv.ofBijective (Er E) (Er_bij E hinj)).symm.toLinearMap

theorem Einv_mem (v : Fin N → ℝ) : Einv E hinj v ∈ degreeLT ℝ N :=
  ((LinearEquiv.ofBijective (Er E) (Er_bij E hinj)).symm v).2

theorem E_Einv (v : Fin N → ℝ) : E (Einv E hinj v) = v :=
  (LinearEquiv.ofBijective (Er E) (Er_bij E hinj)).apply_symm_apply v

theorem Einv_E {f : ℝ[X]} (hf : f ∈ degreeLT ℝ N) : Einv E hinj (E f) = f := by
  have h := hinj _ (Submodule.sub_mem _ (Einv_mem E hinj (E f)) hf)
    (by rw [map_sub, E_Einv, sub_self])
  exact sub_eq_zero.1 h

/-- Differentiation in the coordinates `E`. -/
noncomputable def tau : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
  E.comp (derivative.comp (Einv E hinj))

theorem tau_E {f : ℝ[X]} (hf : f ∈ degreeLT ℝ N) : tau E hinj (E f) = E (derivative f) := by
  simp only [tau, LinearMap.comp_apply, Einv_E E hinj hf]

/-- The matrix of differentiation in the coordinates `E`. -/
noncomputable def T : Matrix (Fin N) (Fin N) ℝ := LinearMap.toMatrix' (tau E hinj)

theorem T_mulVec (v : Fin N → ℝ) : T E hinj *ᵥ v = tau E hinj v :=
  LinearMap.toMatrix'_mulVec _ v

theorem E_C_mul (c : ℝ) (g : ℝ[X]) : E (C c * g) = c • E g := by
  rw [← smul_eq_C_mul, map_smul]

end Inverse

/-! ## Dimension helpers -/

theorem finrank_span_single_le {N : ℕ} (w : Fin N → ℝ) : finrank ℝ (ℝ ∙ w) ≤ 1 :=
  (finrank_span_le_card ({w} : Set (Fin N → ℝ))).trans (by simp)

theorem finrank_sup_le {N : ℕ} (S S' : Submodule ℝ (Fin N → ℝ)) :
    finrank ℝ ↥(S ⊔ S') ≤ finrank ℝ S + finrank ℝ S' :=
  Submodule.finrank_add_le_finrank_add_finrank S S'

theorem finrank_range_vecMulLinear {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) :
    finrank ℝ (LinearMap.range R.vecMulLinear) = R.rank := by
  have e : R.vecMulLinear = Rᵀ.mulVecLin :=
    LinearMap.ext fun v => (Matrix.mulVec_transpose R v).symm
  rw [e, ← Matrix.rank_transpose R]
  rfl

/-! ## The two rank bounds -/

section Bounds

variable {N u g : ℕ} (E : ℝ[X] →ₗ[ℝ] (Fin N → ℝ))
  (hinj : ∀ f ∈ degreeLT ℝ N, E f = 0 → f = 0)
  (x : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ)
  (SA SB : Submodule ℝ (Fin N → ℝ))

theorem rank_R_le (hSB : finrank ℝ SB ≤ g)
    (hJ : ∀ f ∈ degreeLT ℝ N, E (J f) - B *ᵥ E f ∈ SB) :
    (1 - B * T E hinj).rank ≤ g + 1 := by
  have hle : LinearMap.range (1 - B * T E hinj).mulVecLin ≤ (ℝ ∙ E 1) ⊔ SB := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨f, hf, rfl⟩ : ∃ f ∈ degreeLT ℝ N, E f = v :=
      ⟨_, Einv_mem E hinj v, E_Einv E hinj v⟩
    have e1 : (1 - B * T E hinj).mulVecLin (E f) =
        (E (J (derivative f)) - B *ᵥ E (derivative f)) + f.eval 0 • E 1 := by
      have hC : E (C (f.eval 0)) = f.eval 0 • E 1 := by
        rw [← mul_one (C (f.eval 0)), E_C_mul]
      rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
        T_mulVec, tau_E E hinj hf, J_derivative, map_sub, hC]
      abel
    rw [e1]
    exact Submodule.add_mem _ (Submodule.mem_sup_right (hJ _ (derivative_mem hf)))
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  calc (1 - B * T E hinj).rank
      ≤ finrank ℝ ↥((ℝ ∙ E 1) ⊔ SB) := Submodule.finrank_mono hle
    _ ≤ finrank ℝ (ℝ ∙ E 1) + finrank ℝ SB := finrank_sup_le _ _
    _ ≤ g + 1 := by have := finrank_span_single_le (E 1); omega

/-- The block bound: for a space `S` of dimension at most `k` that is closed under `α ↦ α B`,
`S + S T` has dimension at most `k + g + 1`. -/
theorem block_le (hSB : finrank ℝ SB ≤ g)
    (hJ : ∀ f ∈ degreeLT ℝ N, E (J f) - B *ᵥ E f ∈ SB)
    (k : ℕ) (S : Submodule ℝ (Fin N → ℝ)) (hS : finrank ℝ S ≤ k)
    (hSB' : ∀ α ∈ S, α ᵥ* B ∈ S) :
    finrank ℝ ↥(S ⊔ S.map (T E hinj).vecMulLinear) ≤ k + (g + 1) := by
  have hle : S ⊔ S.map (T E hinj).vecMulLinear ≤
      S.map (T E hinj).vecMulLinear ⊔ LinearMap.range (1 - B * T E hinj).vecMulLinear := by
    refine sup_le (fun α hα => ?_) le_sup_left
    have e : α = (α ᵥ* B) ᵥ* T E hinj + α ᵥ* (1 - B * T E hinj) := by
      rw [Matrix.vecMul_sub, Matrix.vecMul_one, ← Matrix.vecMul_vecMul]
      abel
    rw [e]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨α ᵥ* B, hSB' α hα, rfl⟩)
      (Submodule.mem_sup_right ⟨α, rfl⟩)
  have h1 := Submodule.finrank_map_le (T E hinj).vecMulLinear S
  have h2 := rank_R_le E hinj B SB hSB hJ
  have h3 := finrank_range_vecMulLinear (1 - B * T E hinj)
  calc finrank ℝ ↥(S ⊔ S.map (T E hinj).vecMulLinear)
      ≤ finrank ℝ ↥(S.map (T E hinj).vecMulLinear ⊔
          LinearMap.range (1 - B * T E hinj).vecMulLinear) :=
        Submodule.finrank_mono hle
    _ ≤ finrank ℝ ↥(S.map (T E hinj).vecMulLinear) +
        finrank ℝ ↥(LinearMap.range (1 - B * T E hinj).vecMulLinear) := finrank_sup_le _ _
    _ ≤ k + (g + 1) := by omega

/-- The commutator bound: `1 + x T - T x` has rank at most `2 dim SA + 2`. -/
theorem rank_K_le (hSA : finrank ℝ SA ≤ u)
    (hA : ∀ f ∈ degreeLT ℝ N, E (X * f) - (fun i => x i * E f i) ∈ SA) :
    (1 + diagonal x * T E hinj - T E hinj * diagonal x).rank ≤ 2 * u + 2 := by
  have hA' : ∀ f ∈ degreeLT ℝ N, E (X * f) - diagonal x *ᵥ E f ∈ SA := by
    intro f hf
    have e : diagonal x *ᵥ E f = fun i => x i * E f i :=
      funext fun i => Matrix.mulVec_diagonal _ _ _
    rw [e]
    exact hA f hf
  have hle : LinearMap.range (1 + diagonal x * T E hinj - T E hinj * diagonal x).mulVecLin ≤
      (SA ⊔ ((ℝ ∙ E (X ^ (N - 1))) ⊔ (ℝ ∙ tau E hinj (E (X ^ N))))) ⊔ SA.map (tau E hinj) := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨f, hf, rfl⟩ : ∃ f ∈ degreeLT ℝ N, E f = v :=
      ⟨_, Einv_mem E hinj v, E_Einv E hinj v⟩
    have hXf : tau E hinj (E (X * f)) = E f + E (X * derivative f) -
        (f.coeff (N - 1) * N) • E (X ^ (N - 1)) + f.coeff (N - 1) • tau E hinj (E (X ^ N)) := by
      have hsplit : X * f = (X * f - C (f.coeff (N - 1)) * X ^ N) + C (f.coeff (N - 1)) * X ^ N :=
        by ring
      rw [hsplit, map_add E, map_add (tau E hinj), tau_E E hinj (truncX_mem hf),
        derivative_truncX, map_sub, map_add, E_C_mul, E_C_mul, map_smul]
    have key : (1 + diagonal x * T E hinj - T E hinj * diagonal x).mulVecLin (E f) =
        -(E (X * derivative f) - diagonal x *ᵥ E (derivative f)) +
          ((f.coeff (N - 1) * N) • E (X ^ (N - 1)) - f.coeff (N - 1) • tau E hinj (E (X ^ N))) +
          tau E hinj (E (X * f) - diagonal x *ᵥ E f) := by
      rw [map_sub (tau E hinj), hXf, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
        Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        T_mulVec, T_mulVec, tau_E E hinj hf]
      abel
    rw [key]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.neg_mem _ (hA' _ (derivative_mem hf))))
    · refine Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.sub_mem _ ?_ ?_))
      · exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      · exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    · exact Submodule.mem_sup_right (Submodule.mem_map_of_mem (hA' f hf))
  have h1 := finrank_span_single_le (E (X ^ (N - 1)))
  have h2 := finrank_span_single_le (tau E hinj (E (X ^ N)))
  have h3 := Submodule.finrank_map_le (tau E hinj) SA
  have h4 := finrank_sup_le (ℝ ∙ E (X ^ (N - 1))) (ℝ ∙ tau E hinj (E (X ^ N)))
  have h5 := finrank_sup_le SA ((ℝ ∙ E (X ^ (N - 1))) ⊔ (ℝ ∙ tau E hinj (E (X ^ N))))
  have h6 := finrank_sup_le (SA ⊔ ((ℝ ∙ E (X ^ (N - 1))) ⊔ (ℝ ∙ tau E hinj (E (X ^ N)))))
    (SA.map (tau E hinj))
  have h7 := Submodule.finrank_mono hle
  unfold Matrix.rank
  omega

end Bounds

/-- L3 in the form consumed by the commutator lemma: in coordinates where `z` is diagonal up to
`SA` and `J` is strictly lower triangular up to `SB`, the differentiation matrix `T` satisfies the
block bound with `q = dim SB + 1` and the commutator rank bound `r = 2 dim SA + 2`. -/
theorem dcb_inputs {N u g : ℕ} (E : ℝ[X] →ₗ[ℝ] (Fin N → ℝ))
    (hinj : ∀ f ∈ degreeLT ℝ N, E f = 0 → f = 0)
    (x : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ)
    (SA SB : Submodule ℝ (Fin N → ℝ)) (hSA : finrank ℝ SA ≤ u) (hSB : finrank ℝ SB ≤ g)
    (hA : ∀ f ∈ degreeLT ℝ N, E (X * f) - (fun i => x i * E f i) ∈ SA)
    (hJ : ∀ f ∈ degreeLT ℝ N, E (J f) - B *ᵥ E f ∈ SB) :
    ∃ T : Matrix (Fin N) (Fin N) ℝ,
      (∀ (k : ℕ) (S : Submodule ℝ (Fin N → ℝ)), finrank ℝ S ≤ k → (∀ α ∈ S, α ᵥ* B ∈ S) →
        finrank ℝ ↥(S ⊔ S.map T.vecMulLinear) ≤ k + (g + 1)) ∧
      (1 + diagonal x * T - T * diagonal x).rank ≤ 2 * u + 2 :=
  ⟨T E hinj, fun k S hS hSB' => block_le E hinj B SB hSB hJ k S hS hSB',
    rank_K_le E hinj x SA hSA hA⟩


#print axioms RK9Growth.Local.finrank_degreeLT
#print axioms RK9Growth.Local.coeff_eq_zero_of_mem
#print axioms RK9Growth.Local.mem_of_coeff
#print axioms RK9Growth.Local.derivative_mem
#print axioms RK9Growth.Local.X_mul_derivative_mem
#print axioms RK9Growth.Local.truncX_mem
#print axioms RK9Growth.Local.derivative_truncX
#print axioms RK9Growth.Local.Er_bij
#print axioms RK9Growth.Local.Einv_mem
#print axioms RK9Growth.Local.E_Einv
#print axioms RK9Growth.Local.Einv_E
#print axioms RK9Growth.Local.tau_E
#print axioms RK9Growth.Local.T_mulVec
#print axioms RK9Growth.Local.E_C_mul
#print axioms RK9Growth.Local.finrank_span_single_le
#print axioms RK9Growth.Local.finrank_sup_le
#print axioms RK9Growth.Local.finrank_range_vecMulLinear
#print axioms RK9Growth.Local.rank_R_le
#print axioms RK9Growth.Local.block_le
#print axioms RK9Growth.Local.rank_K_le
#print axioms RK9Growth.Local.dcb_inputs

end RK9Growth.Local
