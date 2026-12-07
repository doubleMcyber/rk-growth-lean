import Mathlib
import GrowLean.Local
import GrowLean.Commutator
import GrowLean.Arith
import GrowLean.Basic

/-!
# L2: coordinates for the local theorem, and the lower bound

Setting (ARCHITECTURE.md, L2). `U = D_j ≤ W = D_{j+1}` are subspaces of `ℝ^s`. The evaluation
map `f ↦ f(c)` on polynomials of degree at most `j` is injective modulo `U` (separation, L1).

* A greedy choice of pivots from the top gives a coordinate subspace `Y` complementary to `U`.
  The projection `Λ` onto `Y` along `U` is upper triangular on unit vectors, so `Λ A` is strictly
  lower triangular on `Y`, and multiplication by `c` commutes with `Λ` on `Y`.
* A second greedy choice selects `N` coordinates of `Λ (f(c))` that determine the rest
  triangularly. In these coordinates the hypotheses of `RK9Growth.Local.dcb_inputs` hold with
  both error spaces equal to `Λ W`, of dimension at most `dim W - dim U`.

With the commutator lemma (L4) this gives the local theorem, and with the arithmetic (L5) the
finite, integer and asymptotic lower bounds.
-/

namespace RK9Growth.Pivot

open Polynomial Module Matrix RK9 RK9Lower RK9Growth.Profiles

/-! ## Relative greedy selection -/

section Greedy

variable {ι K M : Type*} [LinearOrder ι] [Fintype ι] [Field K] [AddCommGroup M] [Module K M]

/-- Indices whose vector is new modulo `U` and all earlier vectors. -/
def gsel (w : ι → M) (U : Submodule K M) : Set ι :=
  {k | w k ∉ U ⊔ Submodule.span K (w '' Set.Iio k)}

theorem greedy_span (w : ι → M) (U : Submodule K M) (k : ι) :
    w k ∈ U ⊔ Submodule.span K (w '' (gsel w U ∩ Set.Iic k)) := by
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    by_cases hk : k ∈ gsel w U
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨k, ⟨hk, le_refl k⟩, rfl⟩)
    · have hk' : w k ∈ U ⊔ Submodule.span K (w '' Set.Iio k) := by
        by_contra h
        exact hk h
      have hle : U ⊔ Submodule.span K (w '' Set.Iio k) ≤
          U ⊔ Submodule.span K (w '' (gsel w U ∩ Set.Iic k)) := by
        refine sup_le le_sup_left ?_
        rw [Submodule.span_le]
        rintro _ ⟨i, hi, rfl⟩
        have hsub : w '' (gsel w U ∩ Set.Iic i) ⊆ w '' (gsel w U ∩ Set.Iic k) :=
          Set.image_mono (Set.inter_subset_inter_right _ (Set.Iic_subset_Iic.mpr (le_of_lt hi)))
        have hle' : U ⊔ Submodule.span K (w '' (gsel w U ∩ Set.Iic i)) ≤
            U ⊔ Submodule.span K (w '' (gsel w U ∩ Set.Iic k)) :=
          sup_le_sup_left (Submodule.span_mono hsub) U
        exact hle' (ih i hi)
      exact hle hk'

theorem greedy_indep (w : ι → M) (U : Submodule K M) (a : ι → K)
    (ha : ∀ i, i ∉ gsel w U → a i = 0) (hs : ∑ i, a i • w i ∈ U) : a = 0 := by
  classical
  by_contra hne
  have hS : (Finset.univ.filter fun i => a i ≠ 0).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, by simpa using hi⟩
  obtain ⟨i0, hai0, hgt⟩ : ∃ i0, a i0 ≠ 0 ∧ ∀ i, i0 < i → a i = 0 := by
    refine ⟨_, (Finset.mem_filter.mp (Finset.max'_mem _ hS)).2, fun i hi => ?_⟩
    by_contra h
    exact absurd (Finset.le_max' _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      (not_le.mpr hi)
  have hG : i0 ∈ gsel w U := by
    by_contra h
    exact hai0 (ha i0 h)
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i < i0)
    (fun i => a i • w i)
  have hone : ∑ i ∈ Finset.univ.filter (fun i => ¬ i < i0), a i • w i = a i0 • w i0 := by
    apply Finset.sum_eq_single_of_mem i0 (by simp)
    intro b hb hne
    have : i0 < b := lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hb).2) (Ne.symm hne)
    rw [hgt b this, zero_smul]
  have hrest : ∑ i ∈ Finset.univ.filter (fun i => i < i0), a i • w i ∈
      Submodule.span K (w '' Set.Iio i0) :=
    Submodule.sum_mem _ fun i hi =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩)
  have h1 : a i0 • w i0 ∈ U ⊔ Submodule.span K (w '' Set.Iio i0) := by
    have e : a i0 • w i0 =
        ∑ i, a i • w i - ∑ i ∈ Finset.univ.filter (fun i => i < i0), a i • w i := by
      rw [← hsplit, hone]
      abel
    rw [e]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left hs) (Submodule.mem_sup_right hrest)
  have h2 := Submodule.smul_mem _ (a i0)⁻¹ h1
  rw [inv_smul_smul₀ hai0] at h2
  exact hG h2

/-- Coefficient form of `greedy_span` for `U = ⊥`. -/
theorem greedy_coeff (w : ι → M) (k : ι) :
    ∃ a : ι → K, (∀ i, a i ≠ 0 → i ∈ gsel w (⊥ : Submodule K M) ∧ i ≤ k) ∧
      w k = ∑ i, a i • w i := by
  have h := greedy_span w (⊥ : Submodule K M) k
  rw [bot_sup_eq, Finsupp.mem_span_image_iff_linearCombination] at h
  obtain ⟨l, hl, hlw⟩ := h
  rw [Finsupp.mem_supported'] at hl
  refine ⟨l, fun i hi => ?_, ?_⟩
  · by_contra h
    exact hi (hl i h)
  · rw [← hlw, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ (fun i a => a • w i) (fun i => zero_smul _ _)]

end Greedy

/-! ## Reindexing along an order embedding -/

theorem sum_reindex {s N' : ℕ} {M : Type*} [AddCommMonoid M] (Sel : Finset (Fin s))
    (h : Sel.card = N') (F : Fin s → M) (hF : ∀ i, i ∉ Sel → F i = 0) :
    ∑ i, F i = ∑ b, F (Sel.orderEmbOfFin h b) := by
  rw [← Finset.sum_subset (Finset.subset_univ Sel) (fun i _ hi => hF i hi)]
  conv_lhs => rw [← Finset.map_orderEmbOfFin_univ Sel h]
  rw [Finset.sum_map]
  rfl

/-! ## Coordinate subspaces and the pivot projection -/

section Pivot

variable {s : ℕ}

/-- The unit vector `e_k`, in the form of `pi_eq_sum_univ`. -/
def ev (k : Fin s) : Fin s → ℝ := fun j => if k = j then 1 else 0

theorem sum_ev (v : Fin s → ℝ) : ∑ k, v k • ev k = v := (pi_eq_sum_univ v).symm

/-- Vectors supported on `S`. -/
def coordSp (S : Set (Fin s)) : Submodule ℝ (Fin s → ℝ) where
  carrier := {v | ∀ l, l ∉ S → v l = 0}
  add_mem' := by
    intro a b ha hb l hl
    simp [ha l hl, hb l hl]
  zero_mem' := by
    intro l _
    rfl
  smul_mem' := by
    intro c v hv l hl
    simp [hv l hl]

theorem mem_coordSp {S : Set (Fin s)} {v : Fin s → ℝ} :
    v ∈ coordSp S ↔ ∀ l, l ∉ S → v l = 0 := Iff.rfl

theorem coordSp_mul {S : Set (Fin s)} (x : Fin s → ℝ) {v : Fin s → ℝ} (hv : v ∈ coordSp S) :
    (fun i => x i * v i) ∈ coordSp S := by
  intro l hl
  simp [hv l hl]

/-- Vectors vanishing below `k`. -/
def lowSp (k : Fin s) : Submodule ℝ (Fin s → ℝ) where
  carrier := {v | ∀ l, l < k → v l = 0}
  add_mem' := by
    intro a b ha hb l hl
    simp [ha l hl, hb l hl]
  zero_mem' := by
    intro l _
    rfl
  smul_mem' := by
    intro c v hv l hl
    simp [hv l hl]

variable (U : Submodule ℝ (Fin s → ℝ))

/-- Unit vectors indexed by the reversed order, so that the greedy choice runs from the top. -/
def pw (k : (Fin s)ᵒᵈ) : Fin s → ℝ := ev (OrderDual.ofDual k)

/-- The pivot-free indices: unit vectors that are new modulo `U` and all later unit vectors. -/
def NP : Set (Fin s) := {l | OrderDual.toDual l ∈ gsel (pw (s := s)) U}

theorem pw_mem_Y {k : (Fin s)ᵒᵈ} (hk : k ∈ gsel (pw (s := s)) U) : pw k ∈ coordSp (NP U) := by
  intro l hl
  show (if OrderDual.ofDual k = l then (1 : ℝ) else 0) = 0
  rw [if_neg]
  rintro rfl
  exact hl hk

theorem isCompl_Y : IsCompl (coordSp (NP U)) U := by
  constructor
  · rw [Submodule.disjoint_def]
    intro y hy hyU
    have hsum : ∑ k : (Fin s)ᵒᵈ, y (OrderDual.ofDual k) • pw k = y :=
      (Fintype.sum_equiv OrderDual.toDual (fun x => y x • ev x)
        (fun k => y (OrderDual.ofDual k) • pw k) (fun _ => rfl)).symm.trans (sum_ev y)
    have h := greedy_indep (pw (s := s)) U (fun k => y (OrderDual.ofDual k))
      (fun k hk => hy (OrderDual.ofDual k) hk) (by rw [hsum]; exact hyU)
    funext l
    exact congrFun h (OrderDual.toDual l)
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    rw [← sum_ev v]
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
    have h := greedy_span (pw (s := s)) U (OrderDual.toDual k)
    have hle : Submodule.span ℝ (pw '' (gsel (pw (s := s)) U ∩ Set.Iic (OrderDual.toDual k))) ≤
        coordSp (NP U) := by
      rw [Submodule.span_le]
      rintro _ ⟨k', hk', rfl⟩
      exact pw_mem_Y U hk'.1
    rw [sup_comm]
    exact sup_le_sup_left hle U h

/-- The projection onto the pivot-free coordinates along `U`. -/
noncomputable def Lam : (Fin s → ℝ) →ₗ[ℝ] (Fin s → ℝ) :=
  (coordSp (NP U)).projection U (isCompl_Y U)

theorem ker_Lam : LinearMap.ker (Lam U) = U := Submodule.ker_projection _

theorem Lam_eq_zero {v : Fin s → ℝ} (hv : v ∈ U) : Lam U v = 0 :=
  (Submodule.projection_apply_eq_zero_iff _).mpr hv

theorem sub_Lam_mem (v : Fin s → ℝ) : v - Lam U v ∈ U := Submodule.sub_projection_mem _ v

theorem Lam_mem_Y (v : Fin s → ℝ) : Lam U v ∈ coordSp (NP U) :=
  Submodule.projection_apply_mem _ v

theorem Lam_of_mem_Y {y : Fin s → ℝ} (hy : y ∈ coordSp (NP U)) : Lam U y = y :=
  Submodule.projection_apply_of_mem_left _ hy

/-- `Λ e_k` vanishes below `k`. -/
theorem Lam_ev_low (k l : Fin s) (hl : l < k) : Lam U (ev k) l = 0 := by
  have h := greedy_span (pw (s := s)) U (OrderDual.toDual k)
  have hle : Submodule.span ℝ (pw '' (gsel (pw (s := s)) U ∩ Set.Iic (OrderDual.toDual k))) ≤
      coordSp (NP U) ⊓ lowSp k := by
    rw [Submodule.span_le]
    rintro _ ⟨k', ⟨hk'G, hk'k⟩, rfl⟩
    refine ⟨pw_mem_Y U hk'G, fun m hm => ?_⟩
    show (if OrderDual.ofDual k' = m then (1 : ℝ) else 0) = 0
    rw [if_neg]
    rintro rfl
    exact absurd hm (not_lt.mpr (OrderDual.le_toDual.mp hk'k))
  obtain ⟨u, hu, y, hy, huy⟩ := Submodule.mem_sup.mp (sup_le_sup_left hle U h)
  have e : ev k = u + y := huy.symm
  rw [e, map_add, Lam_eq_zero U hu, zero_add, Lam_of_mem_Y U hy.1]
  exact hy.2 l hl

theorem Lam_lower_apply (v : Fin s → ℝ) (i j : Fin s) (hv : ∀ m, m ≤ j → v m = 0)
    (hij : i ≤ j) : Lam U v i = 0 := by
  rw [← sum_ev v, map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hm : m ≤ j
  · rw [hv m hm, zero_mul]
  · rw [Lam_ev_low U m i (lt_of_le_of_lt hij (not_le.mp hm)), mul_zero]

/-- The matrix of `Λ A`. -/
noncomputable def B0 (A : Matrix (Fin s) (Fin s) ℝ) : Matrix (Fin s) (Fin s) ℝ :=
  LinearMap.toMatrix' (Lam U ∘ₗ A.mulVecLin)

theorem B0_mulVec (A : Matrix (Fin s) (Fin s) ℝ) (v : Fin s → ℝ) :
    B0 U A *ᵥ v = Lam U (A *ᵥ v) := by
  rw [B0, LinearMap.toMatrix'_mulVec]
  rfl

theorem B0_lower (A : Matrix (Fin s) (Fin s) ℝ) (hA : IsExplicit A) (i j : Fin s)
    (hij : i ≤ j) : B0 U A i j = 0 := by
  rw [B0, LinearMap.toMatrix'_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply]
  refine Lam_lower_apply U _ i j (fun m hm => ?_) hij
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, hA m j hm]

end Pivot

/-! ## Selection of `N` coordinates -/

/-- The hypotheses of `RK9Growth.Local.dcb_inputs`, with a lower triangular `B`, for polynomials of
degree below `N` in `M` coordinates. -/
def CoordsP (N M u g : ℕ) : Prop :=
  ∃ (E : ℝ[X] →ₗ[ℝ] (Fin M → ℝ)) (x : Fin M → ℝ) (B : Matrix (Fin M) (Fin M) ℝ)
    (SA SB : Submodule ℝ (Fin M → ℝ)),
    (∀ f ∈ degreeLT ℝ N, E f = 0 → f = 0) ∧ (∀ a b, a ≤ b → B a b = 0) ∧
    finrank ℝ SA ≤ u ∧ finrank ℝ SB ≤ g ∧
    (∀ f ∈ degreeLT ℝ N, E (X * f) - (fun i => x i * E f i) ∈ SA) ∧
    (∀ f ∈ degreeLT ℝ N, E (J f) - B *ᵥ E f ∈ SB)

theorem le_of_coordsP {N M u g : ℕ} (h : CoordsP N M u g) : N ≤ M := by
  obtain ⟨E, _, _, _, _, hinjE, _⟩ := h
  have hφ : Function.Injective (E ∘ₗ (degreeLT ℝ N).subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    exact Subtype.ext (hinjE p p.2 hp)
  have := LinearMap.finrank_le_finrank_of_injective hφ
  rwa [Local.finrank_degreeLT, Module.finrank_fin_fun] at this

section Select

variable {s N u g : ℕ} (Et : ℝ[X] →ₗ[ℝ] (Fin s → ℝ))
  (hinj : ∀ f ∈ degreeLT ℝ N, Et f = 0 → f = 0) (xt : Fin s → ℝ)
  (Bt : Matrix (Fin s) (Fin s) ℝ) (hBt : ∀ i j, i ≤ j → Bt i j = 0)
  (SA SB : Submodule ℝ (Fin s → ℝ)) (hSA : finrank ℝ SA ≤ u) (hSB : finrank ℝ SB ≤ g)
  (hA : ∀ f ∈ degreeLT ℝ N, Et (X * f) - (fun i => xt i * Et f i) ∈ SA)
  (hJ : ∀ f ∈ degreeLT ℝ N, Et (J f) - Bt *ᵥ Et f ∈ SB)
include hinj hBt hSA hSB hA hJ

theorem select_core {N' : ℕ} (σ : Fin N' → Fin s) (hσ : Monotone σ) (γ : Fin s → Fin N' → ℝ)
    (hγ0 : ∀ m b, ¬ σ b ≤ m → γ m b = 0)
    (hγ : ∀ f ∈ degreeLT ℝ N, ∀ m, Et f m = ∑ b, γ m b * Et f (σ b)) : CoordsP N N' u g := by
  refine ⟨LinearMap.funLeft ℝ ℝ σ ∘ₗ Et, fun b => xt (σ b),
    fun a b => ∑ m, Bt (σ a) m * γ m b, SA.map (LinearMap.funLeft ℝ ℝ σ),
    SB.map (LinearMap.funLeft ℝ ℝ σ), ?_, ?_, (Submodule.finrank_map_le _ _).trans hSA,
    (Submodule.finrank_map_le _ _).trans hSB, ?_, ?_⟩
  · intro f hf h0
    apply hinj f hf
    funext m
    rw [Pi.zero_apply, hγ f hf m]
    refine Finset.sum_eq_zero fun b _ => ?_
    have := congrFun h0 b
    simp only [LinearMap.comp_apply, LinearMap.funLeft_apply, Pi.zero_apply] at this
    rw [this, mul_zero]
  · intro a b hab
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hm : σ a ≤ m
    · rw [hBt _ _ hm, zero_mul]
    · rw [hγ0 m b (fun h => hm ((hσ hab).trans h)), mul_zero]
  · intro f hf
    refine ⟨_, hA f hf, ?_⟩
    funext b
    rfl
  · intro f hf
    refine ⟨_, hJ f hf, ?_⟩
    funext a
    show Et (J f) (σ a) - (Bt *ᵥ Et f) (σ a) =
      Et (J f) (σ a) - ((fun a b => ∑ m, Bt (σ a) m * γ m b : Matrix (Fin N') (Fin N') ℝ) *ᵥ
        (fun b => Et f (σ b))) a
    simp only [Matrix.mulVec, dotProduct]
    congr 1
    calc ∑ m, Bt (σ a) m * Et f m = ∑ m, ∑ b, Bt (σ a) m * (γ m b * Et f (σ b)) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← Finset.mul_sum, ← hγ f hf m]
      _ = ∑ b, (∑ m, Bt (σ a) m * γ m b) * Et f (σ b) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          ring

theorem select : CoordsP N N u g := by
  classical
  haveI : FiniteDimensional ℝ (degreeLT ℝ N) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv ℝ N).symm
  let ρ : Fin s → Module.Dual ℝ (degreeLT ℝ N) :=
    fun m => LinearMap.proj m ∘ₗ Et ∘ₗ (degreeLT ℝ N).subtype
  have hρ : ∀ m (p : degreeLT ℝ N), ρ m p = Et p m := fun _ _ => rfl
  let G := gsel ρ (⊥ : Submodule ℝ (Module.Dual ℝ (degreeLT ℝ N)))
  let Sel : Finset (Fin s) := Finset.univ.filter (· ∈ G)
  have hSel : ∀ i, i ∈ Sel ↔ i ∈ G := fun i => by simp [Sel]
  let σ := Sel.orderEmbOfFin rfl
  have hσSel : ∀ b, σ b ∈ Sel := fun b => Sel.orderEmbOfFin_mem rfl b
  choose a ha hρa using greedy_coeff (K := ℝ) ρ
  -- coordinates of every row in terms of the selected rows
  have hrow : ∀ f ∈ degreeLT ℝ N, ∀ m, Et f m = ∑ b, a m (σ b) * Et f (σ b) := by
    intro f hf m
    have h1 := congrArg (fun φ : Module.Dual ℝ (degreeLT ℝ N) => φ ⟨f, hf⟩) (hρa m)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, hρ, smul_eq_mul] at h1
    refine h1.trans ?_
    exact sum_reindex Sel rfl (fun i => a m i * Et f i) (fun i hi => by
      have : a m i = 0 := by
        by_contra h0
        exact hi ((hSel i).mpr (ha m i h0).1)
      rw [this, zero_mul])
  have hcore : CoordsP N Sel.card u g :=
    select_core Et hinj xt Bt hBt SA SB hSA hSB hA hJ σ σ.monotone (fun m b => a m (σ b))
      (fun m b hb => by
        by_contra h0
        exact hb (ha m (σ b) h0).2)
      hrow
  have hle1 : N ≤ Sel.card := le_of_coordsP hcore
  -- the selected rows are independent
  have hindep : LinearIndependent ℝ (fun b => ρ (σ b)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc b
    let e : Fin s → ℝ := Function.extend σ c 0
    have he : ∀ b, e (σ b) = c b := fun b => σ.injective.extend_apply c 0 b
    have hoff : ∀ i, i ∉ Sel → e i = 0 := by
      intro i hi
      refine Function.extend_apply' _ _ _ ?_
      rintro ⟨b', rfl⟩
      exact hi (hσSel b')
    have h0 := greedy_indep ρ ⊥ e (fun i hi => hoff i (fun h => hi ((hSel i).mp h))) (by
      have hre : ∑ i, e i • ρ i = ∑ b, e (σ b) • ρ (σ b) :=
        sum_reindex Sel rfl (fun i => e i • ρ i) (fun i hi => by rw [hoff i hi, zero_smul])
      rw [hre]
      simp only [he]
      have hc' : ∑ b, c b • ρ (σ b) = 0 := hc
      rw [hc']
      exact Submodule.zero_mem _)
    rw [← he b, h0, Pi.zero_apply]
  have hle2 := hindep.fintype_card_le_finrank
  rw [Fintype.card_fin, Subspace.dual_finrank_eq, Local.finrank_degreeLT] at hle2
  have hN : Sel.card = N := le_antisymm hle2 hle1
  rw [hN] at hcore
  exact hcore

end Select

/-! ## From coordinates to the local bound -/

theorem finrank_prefixSp_le (N k : ℕ) : finrank ℝ (Commutator.prefixSp N k) ≤ k := by
  let φ : Commutator.prefixSp N k →ₗ[ℝ] (Fin k → ℝ) :=
    (LinearMap.pi fun i : Fin k =>
      if h : i.val < N then (LinearMap.proj (⟨i.val, h⟩ : Fin N) : (Fin N → ℝ) →ₗ[ℝ] ℝ)
        else 0) ∘ₗ
      (Commutator.prefixSp N k).subtype
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro α hα
    apply Subtype.ext
    funext i
    by_cases hi : i.val < k
    · have := congrFun hα ⟨i.val, hi⟩
      simpa [φ, i.isLt] using this
    · simpa using (Commutator.mem_prefixSp.mp α.2) i (not_lt.mp hi)
  have := LinearMap.finrank_le_finrank_of_injective hφ
  rwa [Module.finrank_fin_fun] at this

theorem prefix_closed {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) (hB : ∀ a b, a ≤ b → B a b = 0)
    (k : ℕ) : ∀ α ∈ Commutator.prefixSp N k, α ᵥ* B ∈ Commutator.prefixSp N k := by
  intro α hα
  rw [Commutator.mem_prefixSp] at hα ⊢
  intro j hj
  simp only [Matrix.vecMul, dotProduct]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : k ≤ i.val
  · rw [hα i hi, zero_mul]
  · rw [hB i j (Fin.le_iff_val_le_val.mpr (by omega)), mul_zero]

theorem bound_of_coordsP {N u g : ℕ} (h : CoordsP N N u g) : N ≤ 4 * (2 * u + 2) * (g + 1) := by
  obtain ⟨E, x, B, SA, SB, hinj, hB, hSA, hSB, hA, hJ⟩ := h
  obtain ⟨T, hblk, hK⟩ := Local.dcb_inputs E hinj x B SA SB hSA hSB hA hJ
  exact Commutator.diagonalCommutatorBlocks x T (g + 1) (2 * u + 2) (by omega)
    (fun k _ => hblk k _ (finrank_prefixSp_le N k) (prefix_closed B hB k)) hK

/-! ## The local theorem for an explicit method -/

/-- Evaluation at the nodes. -/
noncomputable def evN {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) : ℝ[X] →ₗ[ℝ] (Fin s → ℝ) :=
  LinearMap.pi fun i => Polynomial.leval (nodes A i)

theorem evN_apply {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) (f : ℝ[X]) (i : Fin s) :
    evN A f i = f.eval (nodes A i) := rfl

/-- The local theorem (GROWTH_P32_PROOF.md section 5): with `g = dim D_{j+1} - dim D_j`,
`j + 1 ≤ 4 (2g+3)(g+1)` whenever `2j + 1 ≤ p`. -/
theorem local_theorem {s p j : ℕ} {A : Matrix (Fin s) (Fin s) ℝ} {b : Fin s → ℝ}
    (hexp : IsExplicit A) (hA : HasOrder A b p) (hj : 2 * j + 1 ≤ p) :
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
    exact separation A hA hj hf hmem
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

/-! ## The lower bounds -/

theorem growthLowerFinite : GrowthLowerFiniteClaim := by
  intro p s hs
  obtain ⟨A, b, hexp, hA⟩ := hs
  apply Arith.finite_of_increments (halfDeg p) s (fun j => finrank ℝ (defSp A (j + 1)))
  · intro j
    exact Submodule.finrank_mono (defSp_mono A (by omega))
  · calc finrank ℝ (defSp A (halfDeg p + 1)) ≤ finrank ℝ (Fin s → ℝ) := Submodule.finrank_le _
      _ = s := Module.finrank_fin_fun ℝ
  · intro j hj
    have h2 : 2 * j + 1 ≤ p := by
      unfold halfDeg at hj
      omega
    exact local_theorem hexp hA h2

theorem growthLowerInt : GrowthLowerIntClaim := Arith.lowerInt_of_finite growthLowerFinite

theorem growthLower : GrowthLowerClaim := Arith.lower_of_finite growthLowerFinite

/-- The three frozen lower forms together. -/
theorem growthLowerAll : GrowthLowerFiniteClaim ∧ GrowthLowerIntClaim ∧ GrowthLowerClaim :=
  ⟨growthLowerFinite, growthLowerInt, growthLower⟩

/-- The `liminf` form, which the frozen statement treats as faithful only together with an upper
bound (`RK9Growth.Basic.lowerLiminf_of_upper_lower`). -/
theorem growthLowerLiminf_of_upper (hU : GrowthUpperClaim) : GrowthLowerLiminfClaim :=
  Basic.lowerLiminf_of_upper_lower hU growthLower

end RK9Growth.Pivot

#print axioms RK9Growth.Pivot.greedy_span
#print axioms RK9Growth.Pivot.greedy_indep
#print axioms RK9Growth.Pivot.greedy_coeff
#print axioms RK9Growth.Pivot.isCompl_Y
#print axioms RK9Growth.Pivot.Lam_ev_low
#print axioms RK9Growth.Pivot.B0_lower
#print axioms RK9Growth.Pivot.select
#print axioms RK9Growth.Pivot.finrank_prefixSp_le
#print axioms RK9Growth.Pivot.bound_of_coordsP
#print axioms RK9Growth.Pivot.local_theorem
#print axioms RK9Growth.Pivot.growthLowerFinite
#print axioms RK9Growth.Pivot.growthLowerInt
#print axioms RK9Growth.Pivot.growthLower
#print axioms RK9Growth.Pivot.growthLowerAll
#print axioms RK9Growth.Pivot.growthLowerLiminf_of_upper
#print axioms RK9Growth.Pivot.sum_reindex
#print axioms RK9Growth.Pivot.sum_ev
#print axioms RK9Growth.Pivot.mem_coordSp
#print axioms RK9Growth.Pivot.coordSp_mul
#print axioms RK9Growth.Pivot.pw_mem_Y
#print axioms RK9Growth.Pivot.ker_Lam
#print axioms RK9Growth.Pivot.Lam_eq_zero
#print axioms RK9Growth.Pivot.sub_Lam_mem
#print axioms RK9Growth.Pivot.Lam_mem_Y
#print axioms RK9Growth.Pivot.Lam_of_mem_Y
#print axioms RK9Growth.Pivot.Lam_lower_apply
#print axioms RK9Growth.Pivot.B0_mulVec
#print axioms RK9Growth.Pivot.le_of_coordsP
#print axioms RK9Growth.Pivot.select_core
#print axioms RK9Growth.Pivot.prefix_closed
#print axioms RK9Growth.Pivot.evN_apply
