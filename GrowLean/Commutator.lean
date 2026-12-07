import Mathlib

/-!
# A matrix inequality for diagonal commutators (DiagonalCommutatorBlocks)

Let `X = diagonal x` and `K = 1 + X T - T X`. If every block of `T` on rows `< k` and
columns `≥ k` has rank at most `q` and `rank K ≤ r`, then `N ≤ 4 r q`.

Proof (telescoping route): for a polynomial `Q`, put
`G Q = Q'(X) + Q(X) T - T Q(X)`. Its rows lie in `Sp b = Σ_{v<b} rowspace (K X^v)` when
`natDegree Q ≤ b`, a space of dimension at most `b r`. Split the indices into blocks of
length `B = 2q`, let `Q_n` be the nodal polynomial of the distinct nodes of block `n`, and
let `Λ α = Σ_n (α restricted to block n) G(Q_n)`. On the subspace `Z` of vectors whose
block restrictions `α_n` satisfy `α_n T = 0` after the end of every full block, `Λ` is
injective (latest-index test) and `dim Z ≥ N - q ⌊N/B⌋ ≥ N/2`.
-/

open Matrix Module Polynomial

namespace RK9Growth.Commutator

open Matrix Module

/-- Row vectors supported on the first `k` coordinates. -/
def prefixSp (N k : ℕ) : Submodule ℝ (Fin N → ℝ) where
  carrier := {α | ∀ i : Fin N, k ≤ i.val → α i = 0}
  add_mem' := by
    intro a b ha hb i hi
    simp only [Set.mem_ofPred_eq] at ha hb
    simp [ha i hi, hb i hi]
  zero_mem' := by
    intro i _
    rfl
  smul_mem' := by
    intro c a ha i hi
    simp only [Set.mem_ofPred_eq] at ha
    simp [ha i hi]

theorem mem_prefixSp {N k : ℕ} {α : Fin N → ℝ} :
    α ∈ prefixSp N k ↔ ∀ i : Fin N, k ≤ i.val → α i = 0 := Iff.rfl

/-! ### General dimension facts -/

theorem finrank_map_add_inf_ker {N : ℕ} (f : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ))
    (W : Submodule ℝ (Fin N → ℝ)) :
    finrank ℝ ↥(W.map f) + finrank ℝ ↥(W ⊓ LinearMap.ker f) = finrank ℝ W := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict W)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have h2 : finrank ℝ ↥((LinearMap.ker f).comap W.subtype) =
      finrank ℝ ↥(W ⊓ LinearMap.ker f) := by
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
  omega

theorem finrank_le_inf_ker_add {N : ℕ} (f : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ))
    (A : Submodule ℝ (Fin N → ℝ)) :
    finrank ℝ A ≤ finrank ℝ ↥(A ⊓ LinearMap.ker f) + finrank ℝ (LinearMap.range f) := by
  have h := finrank_map_add_inf_ker f A
  have h2 : finrank ℝ ↥(A.map f) ≤ finrank ℝ (LinearMap.range f) :=
    Submodule.finrank_mono LinearMap.map_le_range
  omega

/-- Zero extension of a vector on the first `k` coordinates. -/
def embedPre (N k : ℕ) : (Fin k → ℝ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun v i := if h : i.val < k then v ⟨i.val, h⟩ else 0
  map_add' v w := by
    funext i
    by_cases h : i.val < k <;> simp [h]
  map_smul' c v := by
    funext i
    by_cases h : i.val < k <;> simp [h]

theorem le_finrank_prefixSp {N k : ℕ} (hk : k ≤ N) : k ≤ finrank ℝ (prefixSp N k) := by
  have hinj : Function.Injective (embedPre N k) := by
    intro v w h
    funext t
    have := congrFun h ⟨t.val, lt_of_lt_of_le t.isLt hk⟩
    simpa [embedPre] using this
  have hle : LinearMap.range (embedPre N k) ≤ prefixSp N k := by
    rintro _ ⟨v, rfl⟩
    rw [mem_prefixSp]
    intro i hi
    simp [embedPre, show ¬ i.val < k by omega]
  have h1 := LinearMap.finrank_range_of_inj hinj
  rw [Module.finrank_fin_fun] at h1
  have h2 := Submodule.finrank_mono hle
  omega

/-- Keep the coordinates `j` with `k ≤ j`. -/
def cut (N k : ℕ) : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun α j := if k ≤ j.val then α j else 0
  map_add' a b := by
    funext j
    by_cases h : k ≤ j.val <;> simp [h]
  map_smul' c a := by
    funext j
    by_cases h : k ≤ j.val <;> simp [h]

theorem cut_apply (N k : ℕ) (α : Fin N → ℝ) (j : Fin N) :
    cut N k α j = if k ≤ j.val then α j else 0 := rfl

theorem ker_cut (N k : ℕ) : LinearMap.ker (cut N k) = prefixSp N k := by
  ext α
  simp only [LinearMap.mem_ker, mem_prefixSp, funext_iff, cut_apply, Pi.zero_apply,
    ite_eq_right_iff]

/-- Restriction to block `n`, i.e. to the indices `i` with `i / B = n`. -/
def restr (N B n : ℕ) : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun α i := if i.val / B = n then α i else 0
  map_add' a b := by
    funext i
    by_cases h : i.val / B = n <;> simp [h]
  map_smul' c a := by
    funext i
    by_cases h : i.val / B = n <;> simp [h]

theorem restr_apply (N B n : ℕ) (α : Fin N → ℝ) (i : Fin N) :
    restr N B n α i = if i.val / B = n then α i else 0 := rfl

theorem restr_mem_prefix {N B : ℕ} (hB : 0 < B) (n : ℕ) (α : Fin N → ℝ) :
    restr N B n α ∈ prefixSp N (B * n + B) := by
  rw [mem_prefixSp]
  intro i hi
  rw [restr_apply]
  split_ifs with h
  · exfalso
    have h1 := Nat.div_add_mod i.val B
    have h2 := Nat.mod_lt i.val hB
    rw [h] at h1
    omega
  · rfl

/-! ### The row spaces `Sp b` and the matrices `G Q` -/

/-- `Sp K x b` is the sum of the row spaces of `K * diagonal (x ^ v)` for `v < b`. -/
def Sp {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) : ℕ → Submodule ℝ (Fin N → ℝ)
  | 0 => ⊥
  | v + 1 => Sp K x v ⊔ LinearMap.range (K * diagonal (fun i => x i ^ v)).vecMulLinear

theorem Sp_mono {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) : Monotone (Sp K x) :=
  monotone_nat_of_le_succ (fun n => by
    show Sp K x n ≤ Sp K x n ⊔ _
    exact le_sup_left)

theorem finrank_range_vecMulLinear {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    finrank ℝ (LinearMap.range A.vecMulLinear) = A.rank := by
  have h : A.vecMulLinear = Aᵀ.mulVecLin :=
    LinearMap.ext fun v => (Matrix.mulVec_transpose A v).symm
  rw [h, ← Matrix.rank_transpose A]
  rfl

theorem Sp_finrank {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) (b : ℕ) :
    finrank ℝ (Sp K x b) ≤ b * K.rank := by
  induction b with
  | zero =>
    show finrank ℝ ↥(⊥ : Submodule ℝ (Fin N → ℝ)) ≤ 0 * K.rank
    rw [finrank_bot]
    simp
  | succ v ih =>
    have h1 := Submodule.finrank_add_le_finrank_add_finrank (Sp K x v)
      (LinearMap.range (K * diagonal (fun i => x i ^ v)).vecMulLinear)
    have h2 : finrank ℝ (LinearMap.range (K * diagonal (fun i => x i ^ v)).vecMulLinear)
        ≤ K.rank := by
      rw [finrank_range_vecMulLinear]
      exact Matrix.rank_mul_le_left _ _
    have h3 : finrank ℝ (Sp K x (v + 1)) ≤ finrank ℝ (Sp K x v) +
        finrank ℝ (LinearMap.range (K * diagonal (fun i => x i ^ v)).vecMulLinear) := h1
    rw [add_mul, one_mul]
    omega

/-- `G Q = Q'(X) + Q(X) T - T Q(X)` with `X = diagonal x`. -/
noncomputable def G {N : ℕ} (x : Fin N → ℝ) (T : Matrix (Fin N) (Fin N) ℝ) (Q : ℝ[X]) :
    Matrix (Fin N) (Fin N) ℝ :=
  diagonal (fun i => (derivative Q).eval (x i)) + diagonal (fun i => Q.eval (x i)) * T
    - T * diagonal (fun i => Q.eval (x i))

theorem G_apply {N : ℕ} (x : Fin N → ℝ) (T : Matrix (Fin N) (Fin N) ℝ) (Q : ℝ[X])
    (i j : Fin N) :
    G x T Q i j = (if i = j then (derivative Q).eval (x i) else 0)
      + Q.eval (x i) * T i j - T i j * Q.eval (x j) := by
  simp only [G, Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.diagonal_apply]

theorem G_add {N : ℕ} (x : Fin N → ℝ) (T : Matrix (Fin N) (Fin N) ℝ) (P R : ℝ[X]) :
    G x T (P + R) = G x T P + G x T R := by
  ext i j
  simp only [G_apply, Matrix.add_apply, derivative_add, eval_add]
  split_ifs <;> ring

theorem G_smul {N : ℕ} (x : Fin N → ℝ) (T : Matrix (Fin N) (Fin N) ℝ) (c : ℝ) (P : ℝ[X]) :
    G x T (c • P) = c • G x T P := by
  ext i j
  simp only [G_apply, Matrix.smul_apply, derivative_smul, eval_smul, smul_eq_mul]
  split_ifs <;> ring

theorem G_zero {N : ℕ} (x : Fin N → ℝ) (T : Matrix (Fin N) (Fin N) ℝ) : G x T 0 = 0 := by
  ext i j
  simp [G_apply]

theorem G_one {N : ℕ} (x : Fin N → ℝ) (T : Matrix (Fin N) (Fin N) ℝ) : G x T 1 = 0 := by
  ext i j
  simp [G_apply]

theorem G_X_mul {N : ℕ} (x : Fin N → ℝ) (T : Matrix (Fin N) (Fin N) ℝ) (P : ℝ[X]) :
    G x T (X * P) = diagonal x * G x T P
      + (1 + diagonal x * T - T * diagonal x) * diagonal (fun i => P.eval (x i)) := by
  ext i j
  simp only [G_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.one_apply, derivative_mul, derivative_X, eval_add, eval_mul,
    eval_X, one_mul]
  by_cases h : i = j
  · subst h
    simp only [ite_true]
    ring
  · simp only [h, ite_false]
    ring

theorem G_pow_mem {N : ℕ} (x : Fin N → ℝ) (T : Matrix (Fin N) (Fin N) ℝ) (m : ℕ)
    (α : Fin N → ℝ) :
    α ᵥ* G x T (X ^ m) ∈ Sp (1 + diagonal x * T - T * diagonal x) x m := by
  induction m generalizing α with
  | zero =>
    rw [pow_zero, G_one, vecMul_zero]
    exact Submodule.zero_mem _
  | succ m ih =>
    have e1 : α ᵥ* (diagonal x * G x T (X ^ m)) = (α ᵥ* diagonal x) ᵥ* G x T (X ^ m) :=
      (Matrix.vecMul_vecMul _ _ _).symm
    have e2 : (fun i => (X ^ m : ℝ[X]).eval (x i)) = fun i => x i ^ m := by
      funext i
      simp
    rw [pow_succ', G_X_mul, vecMul_add, e1, e2]
    show _ ∈ Sp _ x m ⊔ _
    exact Submodule.add_mem _ (Submodule.mem_sup_left (ih _))
      (Submodule.mem_sup_right ⟨α, rfl⟩)

theorem G_mem {N : ℕ} (x : Fin N → ℝ) (T : Matrix (Fin N) (Fin N) ℝ) (b : ℕ) (Q : ℝ[X])
    (hQ : Q.natDegree ≤ b) (α : Fin N → ℝ) :
    α ᵥ* G x T Q ∈ Sp (1 + diagonal x * T - T * diagonal x) x b := by
  let C : Submodule ℝ ℝ[X] :=
    { carrier := {P | ∀ β : Fin N → ℝ,
        β ᵥ* G x T P ∈ Sp (1 + diagonal x * T - T * diagonal x) x b}
      add_mem' := by
        intro P R hP hR β
        rw [G_add, vecMul_add]
        exact Submodule.add_mem _ (hP β) (hR β)
      zero_mem' := by
        intro β
        rw [G_zero, vecMul_zero]
        exact Submodule.zero_mem _
      smul_mem' := by
        intro c P hP β
        rw [G_smul, vecMul_smul]
        exact Submodule.smul_mem _ c (hP β) }
  have hdeg : degreeLE ℝ (b : WithBot ℕ) ≤ C := by
    rw [degreeLE_eq_span_X_pow, Submodule.span_le]
    intro P hP
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hP
    obtain ⟨m, hm, rfl⟩ := hP
    intro β
    exact Sp_mono _ x (show m ≤ b by omega) (G_pow_mem x T m β)
  exact hdeg (mem_degreeLE.mpr (degree_le_of_natDegree_le hQ)) α

/-! ### Blocks and nodal polynomials -/

/-- The indices of block `n`. -/
def blk (N B n : ℕ) : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => i.val / B = n)

theorem mem_blk_self {N B : ℕ} (j : Fin N) : j ∈ blk N B (j.val / B) := by
  simp [blk]

theorem card_blk_le (N B n : ℕ) (hB : 0 < B) : (blk N B n).card ≤ B := by
  have h := Finset.card_le_card_of_injOn (fun i : Fin N => i.val)
    (s := blk N B n) (t := Finset.Ico (B * n) (B * n + B)) (by
      intro i hi
      simp only [blk, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        Finset.mem_filter, Finset.mem_coe] at hi
      simp only [Finset.coe_Ico, Set.mem_Ico, Finset.mem_Ico, Finset.mem_coe]
      have h1 := Nat.div_add_mod i.val B
      have h2 := Nat.mod_lt i.val hB
      rw [hi] at h1
      omega) (by
      intro a _ b _ h
      exact Fin.ext h)
  simpa using h

/-- Nodal polynomial of the distinct nodes of block `n`. -/
noncomputable def Qn {N : ℕ} (x : Fin N → ℝ) (B n : ℕ) : ℝ[X] :=
  Lagrange.nodal ((blk N B n).image x) id

theorem Qn_natDegree {N : ℕ} (x : Fin N → ℝ) (B n : ℕ) (hB : 0 < B) :
    (Qn x B n).natDegree ≤ B := by
  rw [Qn, Lagrange.natDegree_nodal]
  exact Finset.card_image_le.trans (card_blk_le N B n hB)

theorem Qn_eval_node {N : ℕ} (x : Fin N → ℝ) (B : ℕ) (j : Fin N) :
    (Qn x B (j.val / B)).eval (x j) = 0 := by
  have hj : x j ∈ (blk N B (j.val / B)).image x := Finset.mem_image_of_mem x (mem_blk_self j)
  exact Lagrange.eval_nodal_at_node (v := id) hj

theorem Qn_deriv_node {N : ℕ} (x : Fin N → ℝ) (B : ℕ) (j : Fin N) :
    (derivative (Qn x B (j.val / B))).eval (x j) ≠ 0 := by
  have hj : x j ∈ (blk N B (j.val / B)).image x := Finset.mem_image_of_mem x (mem_blk_self j)
  have h1 := Lagrange.eval_nodal_derivative_eval_node_eq (v := id) hj
  have h2 := Lagrange.eval_nodal_not_at_node
    (s := ((blk N B (j.val / B)).image x).erase (x j)) (v := id) (x := x j)
    (fun y hy => (Finset.ne_of_mem_erase hy).symm)
  unfold Qn
  rw [show (derivative (Lagrange.nodal ((blk N B (j.val / B)).image x) id)).eval (x j)
      = (Lagrange.nodal (((blk N B (j.val / B)).image x).erase (x j)) id).eval (x j) from h1]
  exact h2

/-! ### The map `Λ` -/

noncomputable def Lam {N : ℕ} (x : Fin N → ℝ) (T : Matrix (Fin N) (Fin N) ℝ) (B : ℕ) :
    (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
  ∑ n ∈ Finset.range N, (G x T (Qn x B n)).vecMulLinear ∘ₗ restr N B n

theorem Lam_apply {N : ℕ} (x : Fin N → ℝ) (T : Matrix (Fin N) (Fin N) ℝ) (B : ℕ)
    (α : Fin N → ℝ) :
    Lam x T B α = ∑ n ∈ Finset.range N, restr N B n α ᵥ* G x T (Qn x B n) := by
  unfold Lam
  rw [LinearMap.sum_apply]
  rfl

theorem Lam_mem {N : ℕ} (x : Fin N → ℝ) (T : Matrix (Fin N) (Fin N) ℝ) (B : ℕ) (hB : 0 < B)
    (α : Fin N → ℝ) :
    Lam x T B α ∈ Sp (1 + diagonal x * T - T * diagonal x) x B := by
  rw [Lam_apply]
  exact Submodule.sum_mem _ (fun n _ => G_mem x T B _ (Qn_natDegree x B n hB) _)

theorem restr_G_apply {N : ℕ} (x : Fin N → ℝ) (T : Matrix (Fin N) (Fin N) ℝ) (B n : ℕ)
    (α : Fin N → ℝ) (j : Fin N) :
    (restr N B n α ᵥ* G x T (Qn x B n)) j
      = restr N B n α j * (derivative (Qn x B n)).eval (x j)
        - (restr N B n α ᵥ* T) j * (Qn x B n).eval (x j) := by
  have h0 : restr N B n α ᵥ* diagonal (fun i => (Qn x B n).eval (x i)) = 0 := by
    funext i
    rw [vecMul_diagonal, restr_apply]
    by_cases h : i.val / B = n
    · subst h
      rw [if_pos rfl, Qn_eval_node, mul_zero]
      rfl
    · rw [if_neg h, zero_mul]
      rfl
  rw [G, vecMul_sub, vecMul_add, ← vecMul_vecMul, ← vecMul_vecMul, h0, zero_vecMul]
  simp only [Pi.sub_apply, add_zero, vecMul_diagonal]

/-! ### The subspace `Z` -/

/-- The tail of `(α restricted to block n) * T` after the end of block `n`. -/
def tau {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (B n : ℕ) : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
  cut N (B * n + B) ∘ₗ T.vecMulLinear ∘ₗ restr N B n

def Zr {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (B : ℕ) : ℕ → Submodule ℝ (Fin N → ℝ)
  | 0 => ⊤
  | n + 1 => Zr T B n ⊓ LinearMap.ker (tau T B n)

theorem Zr_mem {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (B : ℕ) (m : ℕ) (α : Fin N → ℝ)
    (h : α ∈ Zr T B m) : ∀ n < m, tau T B n α = 0 := by
  induction m with
  | zero => intro n hn; omega
  | succ m ih =>
    intro n hn
    have h' : α ∈ Zr T B m ⊓ LinearMap.ker (tau T B m) := h
    rw [Submodule.mem_inf] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | heq
    · exact ih h'.1 n hlt
    · subst heq
      exact h'.2

theorem tau_rank {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (q B n : ℕ) (hB : 0 < B)
    (hblock : ∀ k ≤ N,
      finrank ℝ ↥(prefixSp N k ⊔ (prefixSp N k).map T.vecMulLinear) ≤ k + q)
    (hk : B * n + B ≤ N) : finrank ℝ (LinearMap.range (tau T B n)) ≤ q := by
  have hsub : LinearMap.range (tau T B n) ≤
      ((prefixSp N (B * n + B)).map T.vecMulLinear).map (cut N (B * n + B)) := by
    rintro _ ⟨α, rfl⟩
    exact Submodule.mem_map.mpr ⟨restr N B n α ᵥ* T,
      Submodule.mem_map.mpr ⟨restr N B n α, restr_mem_prefix hB n α, rfl⟩, rfl⟩
  have h1 := finrank_map_add_inf_ker (cut N (B * n + B))
    ((prefixSp N (B * n + B)).map T.vecMulLinear)
  rw [ker_cut] at h1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq
    ((prefixSp N (B * n + B)).map T.vecMulLinear) (prefixSp N (B * n + B))
  have h3 := hblock (B * n + B) hk
  rw [sup_comm] at h3
  have h4 := le_finrank_prefixSp (N := N) hk
  have h5 := Submodule.finrank_mono hsub
  omega

theorem Zr_finrank {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (q B : ℕ) (hB : 0 < B)
    (hblock : ∀ k ≤ N,
      finrank ℝ ↥(prefixSp N k ⊔ (prefixSp N k).map T.vecMulLinear) ≤ k + q) :
    ∀ m, B * m ≤ N → N ≤ finrank ℝ (Zr T B m) + m * q := by
  intro m
  induction m with
  | zero =>
    intro _
    show N ≤ finrank ℝ ↥(⊤ : Submodule ℝ (Fin N → ℝ)) + 0 * q
    rw [finrank_top, Module.finrank_fin_fun]
    omega
  | succ m ih =>
    intro hm
    have hm' : B * m + B ≤ N := by rw [Nat.mul_succ] at hm; exact hm
    have h0 := ih (by omega)
    have h1 := finrank_le_inf_ker_add (tau T B m) (Zr T B m)
    have h2 := tau_rank T q B m hB hblock hm'
    have h3 : finrank ℝ (Zr T B (m + 1)) =
        finrank ℝ ↥(Zr T B m ⊓ LinearMap.ker (tau T B m)) := rfl
    rw [add_mul, one_mul]
    omega

theorem Lam_inj {N : ℕ} (x : Fin N → ℝ) (T : Matrix (Fin N) (Fin N) ℝ) (B : ℕ) (hB : 0 < B)
    (α : Fin N → ℝ) (hZ : α ∈ Zr T B (N / B)) (h0 : Lam x T B α = 0) : α = 0 := by
  by_contra hne
  have hs : (Finset.univ.filter (fun i => α i ≠ 0)).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, by simpa using hi⟩
  have hjmem := Finset.max'_mem _ hs
  set j := (Finset.univ.filter (fun i => α i ≠ 0)).max' hs with hj
  have hjα : α j ≠ 0 := by simpa using hjmem
  have hmax : ∀ i, α i ≠ 0 → i ≤ j := fun i hi => Finset.le_max' _ i (by simpa using hi)
  have hτ := Zr_mem T B (N / B) α hZ
  have hsum := congrFun h0 j
  rw [Lam_apply, Finset.sum_apply, Pi.zero_apply] at hsum
  have hjN : j.val / B ∈ Finset.range N := by
    rw [Finset.mem_range]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) j.isLt
  rw [Finset.sum_eq_single (j.val / B)] at hsum
  · rw [restr_G_apply, restr_apply, if_pos rfl, Qn_eval_node, mul_zero, sub_zero] at hsum
    exact hjα ((mul_eq_zero.mp hsum).resolve_right (Qn_deriv_node x B j))
  · intro n _ hne'
    rw [restr_G_apply, restr_apply, if_neg (Ne.symm hne'), zero_mul, zero_sub, neg_eq_zero]
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have hdiv : j.val / B ≤ N / B := Nat.div_le_div_right (le_of_lt j.isLt)
      have ht := congrFun (hτ n (by omega)) j
      have hle : B * n + B ≤ j.val := by
        have h1 := Nat.mul_le_mul (le_refl B) (show n + 1 ≤ j.val / B by omega)
        have h2 := Nat.div_add_mod j.val B
        rw [Nat.mul_add, Nat.mul_one] at h1
        omega
      have e : tau T B n α j = (restr N B n α ᵥ* T) j := by
        show cut N (B * n + B) (restr N B n α ᵥ* T) j = _
        rw [cut_apply, if_pos hle]
      rw [← e, ht]
      simp
    · have hr : restr N B n α = 0 := by
        funext i
        rw [restr_apply]
        split_ifs with h
        · by_contra hai
          have hij : i.val ≤ j.val := hmax i hai
          have : i.val / B ≤ j.val / B := Nat.div_le_div_right hij
          omega
        · rfl
      rw [hr, zero_vecMul]
      simp
  · intro hni
    exact absurd hjN hni

/-! ### The theorem -/

theorem diagonalCommutatorBlocks {N : ℕ} (x : Fin N → ℝ) (T : Matrix (Fin N) (Fin N) ℝ)
    (q r : ℕ) (hq : 0 < q)
    (hblock : ∀ k ≤ N, finrank ℝ ↥(prefixSp N k ⊔ (prefixSp N k).map T.vecMulLinear) ≤ k + q)
    (hK : (1 + diagonal x * T - T * diagonal x).rank ≤ r) : N ≤ 4 * r * q := by
  have hB : 0 < 2 * q := by omega
  have hfin : finrank ℝ (Zr T (2 * q) (N / (2 * q))) ≤
      finrank ℝ (Sp (1 + diagonal x * T - T * diagonal x) x (2 * q)) := by
    let f := (Lam x T (2 * q)).domRestrict (Zr T (2 * q) (N / (2 * q)))
    have hinj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro a ha
      exact (Submodule.coe_eq_zero).mp (Lam_inj x T (2 * q) hB a a.2 ha)
    have h1 := LinearMap.finrank_range_of_inj hinj
    rw [LinearMap.range_domRestrict] at h1
    rw [← h1]
    apply Submodule.finrank_mono
    rintro _ ⟨α, -, rfl⟩
    exact Lam_mem x T (2 * q) hB α
  have hZ := Zr_finrank T q (2 * q) hB hblock (N / (2 * q)) (Nat.mul_div_le N (2 * q))
  have hS := Sp_finrank (1 + diagonal x * T - T * diagonal x) x (2 * q)
  have hBr : 2 * q * (1 + diagonal x * T - T * diagonal x).rank ≤ 2 * q * r :=
    Nat.mul_le_mul (le_refl _) hK
  have hdiv := Nat.div_add_mod N (2 * q)
  have e1 : 2 * q * (N / (2 * q)) = 2 * (N / (2 * q) * q) := by ring
  have e2 : 4 * r * q = 2 * (2 * q * r) := by ring
  rw [e1] at hdiv
  rw [e2]
  omega

end RK9Growth.Commutator

#print axioms RK9Growth.Commutator.mem_prefixSp
#print axioms RK9Growth.Commutator.finrank_map_add_inf_ker
#print axioms RK9Growth.Commutator.finrank_le_inf_ker_add
#print axioms RK9Growth.Commutator.le_finrank_prefixSp
#print axioms RK9Growth.Commutator.cut_apply
#print axioms RK9Growth.Commutator.ker_cut
#print axioms RK9Growth.Commutator.restr_apply
#print axioms RK9Growth.Commutator.restr_mem_prefix
#print axioms RK9Growth.Commutator.Sp_mono
#print axioms RK9Growth.Commutator.finrank_range_vecMulLinear
#print axioms RK9Growth.Commutator.Sp_finrank
#print axioms RK9Growth.Commutator.G_apply
#print axioms RK9Growth.Commutator.G_add
#print axioms RK9Growth.Commutator.G_smul
#print axioms RK9Growth.Commutator.G_zero
#print axioms RK9Growth.Commutator.G_one
#print axioms RK9Growth.Commutator.G_X_mul
#print axioms RK9Growth.Commutator.G_pow_mem
#print axioms RK9Growth.Commutator.G_mem
#print axioms RK9Growth.Commutator.mem_blk_self
#print axioms RK9Growth.Commutator.card_blk_le
#print axioms RK9Growth.Commutator.Qn_natDegree
#print axioms RK9Growth.Commutator.Qn_eval_node
#print axioms RK9Growth.Commutator.Qn_deriv_node
#print axioms RK9Growth.Commutator.Lam_apply
#print axioms RK9Growth.Commutator.Lam_mem
#print axioms RK9Growth.Commutator.restr_G_apply
#print axioms RK9Growth.Commutator.Zr_mem
#print axioms RK9Growth.Commutator.tau_rank
#print axioms RK9Growth.Commutator.Zr_finrank
#print axioms RK9Growth.Commutator.Lam_inj
#print axioms RK9Growth.Commutator.diagonalCommutatorBlocks
