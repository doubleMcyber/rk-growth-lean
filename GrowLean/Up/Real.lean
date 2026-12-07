import GrowLean.Up.Tree

/-!
# Realizable values and stage counting (glup)

* A state is a `ℚ`-submodule `S` of `RTree → ℝ` (the span of the field calls made so far).
* `Real S V`: the dense value `V : RTree → ℝ[X]` is a `ℚ`-combination of `C (v t) * ψ` with
  `v ∈ S` and `ψ ∈ ℚ[X]`. It is closed under every `ℝ`-linear map of `ℝ[X]` that is defined over
  `ℚ` (`real_map'`), evaluation at a rational time lands in `S` (`eval_mem`), and Lagrange
  interpolation of values in `S` is real (`real_interp`).
* `Ach c S`: some explicit rational `c`-stage tableau has stage values spanning a space that
  contains `S`. `Grow S T k`: `S ≤ T`, and `k` more stages turn any tableau for `S` into one for
  `T`. One field call `hf a` with `a ∈ S` costs one stage (`grow_call`).
* `hasOrder_of_ach`: a value `b ∈ S` with `b t = 1/γ(t)` for `|t| ≤ p` gives a rational explicit
  tableau of order `p` with `c` stages. This replaces the "for completeness" paragraph of
  QUAD_SHARP_PROOF.md section 4 by a direct identity on the frozen `stageWeight`.
-/

namespace RK9Growth.Up

open RK9 RK9.RTree Polynomial

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

abbrev Val := RTree → ℝ

/-- `ℚ[X] → ℝ[X]`. -/
noncomputable abbrev qmap (ψ : ℚ[X]) : ℝ[X] := ψ.map (Rat.castHom ℝ)

theorem eval_qmap (ψ : ℚ[X]) (x : ℚ) : (qmap ψ).eval (x : ℝ) = ((ψ.eval x : ℚ) : ℝ) := by
  unfold qmap
  rw [eval_map]
  exact eval₂_at_apply (Rat.castHom ℝ) x

theorem natDegree_qmap (ψ : ℚ[X]) : (qmap ψ).natDegree = ψ.natDegree :=
  natDegree_map _

/-! ## Realizable dense values -/

def gens (S : Submodule ℚ Val) : Set (RTree → ℝ[X]) :=
  {V | ∃ v ∈ S, ∃ ψ : ℚ[X], V = fun t => C (v t) * qmap ψ}

noncomputable def RealSub (S : Submodule ℚ Val) : Submodule ℚ (RTree → ℝ[X]) :=
  Submodule.span ℚ (gens S)

def Real (S : Submodule ℚ Val) (V : RTree → ℝ[X]) : Prop := V ∈ RealSub S

variable {S T : Submodule ℚ Val}

theorem real_gen {v : Val} (hv : v ∈ S) (ψ : ℚ[X]) : Real S (fun t => C (v t) * qmap ψ) :=
  Submodule.subset_span ⟨v, hv, ψ, rfl⟩

theorem real_zero : Real S 0 := (RealSub S).zero_mem

theorem real_add {V W : RTree → ℝ[X]} (hV : Real S V) (hW : Real S W) : Real S (V + W) :=
  (RealSub S).add_mem hV hW

theorem real_sub {V W : RTree → ℝ[X]} (hV : Real S V) (hW : Real S W) : Real S (V - W) :=
  (RealSub S).sub_mem hV hW

theorem real_smul (q : ℚ) {V : RTree → ℝ[X]} (hV : Real S V) : Real S (q • V) :=
  (RealSub S).smul_mem q hV

theorem real_sum {ι : Type*} (s : Finset ι) {V : ι → RTree → ℝ[X]} (h : ∀ i ∈ s, Real S (V i)) :
    Real S (∑ i ∈ s, V i) :=
  (RealSub S).sum_mem h

theorem real_mono (hST : S ≤ T) {V : RTree → ℝ[X]} (hV : Real S V) : Real T V := by
  refine Submodule.span_mono ?_ hV
  rintro _ ⟨v, hv, ψ, rfl⟩
  exact ⟨v, hST hv, ψ, rfl⟩

/-- Linear maps defined over `ℚ` preserve realizability. -/
theorem real_map (Φ : ℝ[X] →ₗ[ℝ] ℝ[X]) (φ : ℚ[X] → ℚ[X]) (hΦ : ∀ ψ, Φ (qmap ψ) = qmap (φ ψ))
    {V : RTree → ℝ[X]} (hV : Real S V) : Real S (fun t => Φ (V t)) := by
  have hV' : V ∈ Submodule.span ℚ (gens S) := hV
  clear hV
  induction hV' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, ψ, rfl⟩ := hx
    have : (fun t => Φ (C (v t) * qmap ψ)) = fun t => C (v t) * qmap (φ ψ) := by
      funext t
      rw [← smul_eq_C_mul, map_smul, hΦ, smul_eq_C_mul]
    rw [this]
    exact real_gen hv _
  | zero =>
    have : (fun t => Φ ((0 : RTree → ℝ[X]) t)) = 0 := by funext t; simp
    rw [this]; exact real_zero
  | add x y _ _ hx hy =>
    have : (fun t => Φ ((x + y) t)) = (fun t => Φ (x t)) + (fun t => Φ (y t)) := by
      funext t; simp
    rw [this]; exact real_add hx hy
  | smul q x _ hx =>
    have : (fun t => Φ ((q • x) t)) = q • (fun t => Φ (x t)) := by
      funext t; simp only [Pi.smul_apply]; exact map_rat_smul Φ q (x t)
    rw [this]; exact real_smul q hx

/-- `real_map` for a map given by its additivity and `ℝ`-homogeneity. -/
theorem real_map' (Φ : ℝ[X] → ℝ[X]) (hadd : ∀ p q, Φ (p + q) = Φ p + Φ q)
    (hmul : ∀ (r : ℝ) p, Φ (C r * p) = C r * Φ p) (φ : ℚ[X] → ℚ[X])
    (hΦ : ∀ ψ, Φ (qmap ψ) = qmap (φ ψ)) {V : RTree → ℝ[X]} (hV : Real S V) :
    Real S (fun t => Φ (V t)) :=
  real_map
    { toFun := Φ
      map_add' := hadd
      map_smul' := fun r p => by rw [smul_eq_C_mul, smul_eq_C_mul, RingHom.id_apply, hmul] }
    φ hΦ hV

theorem real_J {V : RTree → ℝ[X]} (hV : Real S V) : Real S (fun t => J (V t)) :=
  real_map' J J_add (fun r p => J_C_mul r p) J (fun ψ => (map_J (Rat.castHom ℝ) ψ).symm) hV

theorem real_iterate_J (k : ℕ) {V : RTree → ℝ[X]} (hV : Real S V) :
    Real S (fun t => J^[k] (V t)) := by
  induction k with
  | zero => simpa using hV
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact real_J ih

theorem real_derivative {V : RTree → ℝ[X]} (hV : Real S V) :
    Real S (fun t => derivative (V t)) :=
  real_map derivative (fun ψ => derivative ψ) (fun ψ => (derivative_map ψ _)) hV

theorem real_iterate_derivative (k : ℕ) {V : RTree → ℝ[X]} (hV : Real S V) :
    Real S (fun t => derivative^[k] (V t)) := by
  induction k with
  | zero => simpa using hV
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact real_derivative ih

theorem real_mul_qmap (ψ0 : ℚ[X]) {V : RTree → ℝ[X]} (hV : Real S V) :
    Real S (fun t => V t * qmap ψ0) :=
  real_map' (fun p => p * qmap ψ0) (fun p q => add_mul p q _) (fun r p => mul_assoc _ _ _)
    (fun ψ => ψ * ψ0) (fun ψ => by simp [qmap, Polynomial.map_mul]) hV

theorem real_qmap_mul (ψ0 : ℚ[X]) {V : RTree → ℝ[X]} (hV : Real S V) :
    Real S (fun t => qmap ψ0 * V t) := by
  simpa only [mul_comm] using real_mul_qmap ψ0 hV

theorem real_modByMonic {M : ℚ[X]} (hM : M.Monic) {V : RTree → ℝ[X]} (hV : Real S V) :
    Real S (fun t => V t %ₘ qmap M) :=
  real_map (modByMonicHom (qmap M)) (fun ψ => ψ %ₘ M)
    (fun ψ => by rw [modByMonicHom_apply]; exact (map_modByMonic _ hM).symm) hV

theorem divByMonic_add' {M : ℝ[X]} (hM : M.Monic) (p q : ℝ[X]) :
    (p + q) /ₘ M = p /ₘ M + q /ₘ M := by
  by_cases h1 : M = 1
  · subst h1; simp
  have hdeg : (p %ₘ M + q %ₘ M).degree < M.degree :=
    (degree_add_le _ _).trans_lt (max_lt (degree_modByMonic_lt _ hM) (degree_modByMonic_lt _ hM))
  refine (div_modByMonic_unique (p /ₘ M + q /ₘ M) (p %ₘ M + q %ₘ M) hM ⟨?_, hdeg⟩).1
  have h1 := modByMonic_add_div p M
  have h2 := modByMonic_add_div q M
  linear_combination h1 + h2

theorem divByMonic_C_mul' {M : ℝ[X]} (hM : M.Monic) (r : ℝ) (p : ℝ[X]) :
    (C r * p) /ₘ M = C r * (p /ₘ M) := by
  by_cases h1 : M = 1
  · subst h1; simp
  refine (div_modByMonic_unique (C r * (p /ₘ M)) (C r * (p %ₘ M)) hM ⟨?_, ?_⟩).1
  · have h := modByMonic_add_div p M
    linear_combination C r * h
  · rw [← smul_eq_C_mul]
    exact (degree_smul_le r _).trans_lt (degree_modByMonic_lt _ hM)

theorem real_divByMonic {M : ℚ[X]} (hM : M.Monic) {V : RTree → ℝ[X]} (hV : Real S V) :
    Real S (fun t => V t /ₘ qmap M) :=
  real_map' (fun p => p /ₘ qmap M) (divByMonic_add' (hM.map _)) (divByMonic_C_mul' (hM.map _))
    (fun ψ => ψ /ₘ M) (fun ψ => (map_divByMonic _ hM).symm) hV

/-- Dropping the constant term. -/
theorem real_sub_const {V : RTree → ℝ[X]} (hV : Real S V) :
    Real S (fun t => V t - C ((V t).eval 0)) :=
  real_map' (fun p => p - C (p.eval 0)) (fun p q => by simp only [eval_add, C_add]; ring)
    (fun r p => by simp only [eval_mul, eval_C, C_mul]; ring) (fun ψ => ψ - C (ψ.eval 0))
    (fun ψ => by
      simp only [qmap, Polynomial.map_sub, map_C]
      congr 2
      rw [show (0 : ℝ) = Rat.castHom ℝ 0 by simp, eval_map, eval₂_at_apply]) hV

/-! ## Evaluation and interpolation -/

theorem eval_mem {V : RTree → ℝ[X]} (hV : Real S V) (x : ℚ) :
    (fun t => (V t).eval (x : ℝ)) ∈ S := by
  have hV' : V ∈ Submodule.span ℚ (gens S) := hV
  clear hV
  induction hV' using Submodule.span_induction with
  | mem W hW =>
    obtain ⟨v, hv, ψ, rfl⟩ := hW
    have : (fun t => (C (v t) * qmap ψ).eval (x : ℝ)) = (ψ.eval x) • v := by
      funext t
      rw [eval_mul, eval_C, eval_qmap, Pi.smul_apply, Rat.smul_def, mul_comm]
    rw [this]; exact S.smul_mem _ hv
  | zero =>
    have : (fun t => ((0 : RTree → ℝ[X]) t).eval (x : ℝ)) = 0 := by funext t; simp
    rw [this]; exact S.zero_mem
  | add V W _ _ hV hW =>
    have : (fun t => ((V + W) t).eval (x : ℝ)) =
        (fun t => (V t).eval (x : ℝ)) + (fun t => (W t).eval (x : ℝ)) := by
      funext t; simp
    rw [this]; exact S.add_mem hV hW
  | smul q V _ hV =>
    have : (fun t => ((q • V) t).eval (x : ℝ)) = q • (fun t => (V t).eval (x : ℝ)) := by
      funext t; simp only [Pi.smul_apply]; exact eval_smul _ _ _
    rw [this]; exact S.smul_mem q hV

theorem eval_mem_nat {V : RTree → ℝ[X]} (hV : Real S V) (j : ℕ) :
    (fun t => (V t).eval (j : ℝ)) ∈ S := by
  simpa using eval_mem hV (j : ℚ)

/-- Lagrange interpolation of `w 0, ..., w (m-1)` at the nodes `0, ..., m - 1`. -/
noncomputable def interp (m : ℕ) (w : ℕ → Val) : RTree → ℝ[X] :=
  fun t => ∑ i ∈ Finset.range m, C (w i t) * qmap (lbasis ℚ m i)

theorem real_interp {m : ℕ} {w : ℕ → Val} (hw : ∀ i < m, w i ∈ S) : Real S (interp m w) := by
  have : interp m w = ∑ i ∈ Finset.range m, (fun t => C (w i t) * qmap (lbasis ℚ m i)) := by
    funext t; simp [interp, Finset.sum_apply]
  rw [this]
  exact real_sum _ fun i hi => real_gen (hw i (Finset.mem_range.mp hi)) _

theorem eval_interp {m j : ℕ} (hj : j < m) (w : ℕ → Val) (t : RTree) :
    (interp m w t).eval (j : ℝ) = w j t := by
  have hjq : ((j : ℚ) : ℝ) = (j : ℝ) := by simp
  rw [← hjq, interp, eval_finset_sum]
  simp only [eval_mul, eval_C, eval_qmap]
  rw [Finset.sum_eq_single j]
  · rw [eval_lbasis hj hj, if_pos rfl]; simp
  · intro i hi hij
    rw [eval_lbasis (Finset.mem_range.mp hi) hj, if_neg hij]; simp
  · intro h; exact absurd (Finset.mem_range.mpr hj) h

theorem natDegree_interp_le (m : ℕ) (w : ℕ → Val) (t : RTree) :
    (interp m w t).natDegree ≤ m - 1 := by
  unfold interp
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_qmap, natDegree_lbasis (Finset.mem_range.mp hi)]

/-- A polynomial of degree `< m` is the interpolant of its values. -/
theorem interp_eval {m : ℕ} {P : RTree → ℝ[X]} (hP : ∀ t, (P t).natDegree < m) :
    interp m (fun j t => (P t).eval (j : ℝ)) = P := by
  funext t
  refine eq_of_eval_nodes (m := m) ?_ (hP t) fun j hj => ?_
  · have := natDegree_interp_le m (fun j t => (P t).eval (j : ℝ)) t
    have : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (hP t)
    omega
  · exact eval_interp hj _ t

/-! ## Stage counting -/

theorem stageWeightList_eq {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) (i : Fin s) :
    ∀ ts : List RTree,
      stageWeightList A ts i = (ts.map fun u => ∑ j, A i j * stageWeight A u j).prod
  | [] => by simp [stageWeightList]
  | u :: us => by
    simp only [stageWeightList, List.map_cons, List.prod_cons]
    rw [stageWeightList_eq A i us]

theorem stageWeight_node_eq {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) (ts : List RTree) (i : Fin s) :
    stageWeight A (node ts) i = (ts.map fun u => ∑ j, A i j * stageWeight A u j).prod := by
  simp only [stageWeight]
  exact stageWeightList_eq A i ts

/-- Stage values of a rational tableau. -/
noncomputable def gv {c : ℕ} (A : Matrix (Fin c) (Fin c) ℚ) (j : Fin c) : Val :=
  fun t => stageWeight (A.map (fun x : ℚ => (x : ℝ))) t j

def Ach (c : ℕ) (S : Submodule ℚ Val) : Prop :=
  ∃ A : Matrix (Fin c) (Fin c) ℚ, IsExplicit (A.map (fun x : ℚ => (x : ℝ))) ∧
    S ≤ Submodule.span ℚ (Set.range (gv A))

theorem ach_zero : Ach 0 ⊥ := ⟨0, fun i => i.elim0, bot_le⟩

theorem ach_mono {c : ℕ} (h : Ach c S) (hTS : T ≤ S) : Ach c T := by
  obtain ⟨A, hA, hS⟩ := h
  exact ⟨A, hA, hTS.trans hS⟩

/-- The tableau extended by one stage whose argument has coefficients `α`. -/
def extA {c : ℕ} (A : Matrix (Fin c) (Fin c) ℚ) (α : Fin c → ℚ) :
    Matrix (Fin (c + 1)) (Fin (c + 1)) ℚ :=
  fun i j => Fin.lastCases (motive := fun _ => ℚ) (Fin.lastCases (motive := fun _ => ℚ) 0 α j)
    (fun i' => Fin.lastCases (motive := fun _ => ℚ) 0 (fun j' => A i' j') j) i

theorem stageWeight_extA_castSucc {c : ℕ} (A : Matrix (Fin c) (Fin c) ℚ) (α : Fin c → ℚ) :
    ∀ (t : RTree) (j : Fin c), stageWeight ((extA A α).map (fun x : ℚ => (x : ℝ))) t j.castSucc =
      stageWeight (A.map (fun x : ℚ => (x : ℝ))) t j := by
  intro t
  induction t using tree_ind with
  | h ts ih =>
    intro j
    rw [stageWeight_node_eq, stageWeight_node_eq]
    congr 1
    refine List.map_congr_left fun u hu => ?_
    rw [Fin.sum_univ_castSucc]
    simp [Matrix.map_apply, extA, ih u hu]

theorem stageWeight_extA_last {c : ℕ} (A : Matrix (Fin c) (Fin c) ℚ) (α : Fin c → ℚ) (t : RTree) :
    stageWeight ((extA A α).map (fun x : ℚ => (x : ℝ))) t (Fin.last c) =
      hf (∑ j, α j • gv A j) t := by
  cases t with
  | node ts =>
    rw [stageWeight_node_eq, hf_node]
    congr 1
    refine List.map_congr_left fun u hu => ?_
    rw [Fin.sum_univ_castSucc]
    simp [Matrix.map_apply, extA, stageWeight_extA_castSucc, Finset.sum_apply, Rat.smul_def, gv]

theorem ach_snoc {c : ℕ} {a : Val} (h : Ach c S) (ha : a ∈ S) :
    Ach (c + 1) (S ⊔ Submodule.span ℚ {hf a}) := by
  obtain ⟨A, hA, hS⟩ := h
  obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hS ha)
  refine ⟨extA A α, ?_, ?_⟩
  · intro i j hij
    simp only [Matrix.map_apply]
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp [extA]
      | cast j => exact absurd hij (by simp [Fin.le_def])
    | cast i =>
      induction j using Fin.lastCases with
      | last => simp [extA]
      | cast j =>
        have := hA i j (Fin.castSucc_le_castSucc_iff.mp hij)
        simpa [extA, Matrix.map_apply] using this
  · have hcs : ∀ j, gv (extA A α) j.castSucc = gv A j := fun j =>
      funext fun t => stageWeight_extA_castSucc A α t j
    have hl : gv (extA A α) (Fin.last c) = hf a := by
      funext t; rw [← hα]; exact stageWeight_extA_last A α t
    refine sup_le (hS.trans (Submodule.span_mono ?_)) ?_
    · rintro _ ⟨j, rfl⟩; exact ⟨j.castSucc, hcs j⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span ⟨Fin.last c, hl⟩

theorem ach_pad {c : ℕ} (h : Ach c S) (n : ℕ) : Ach (c + n) S := by
  induction n with
  | zero => simpa using h
  | succ n ih => exact ach_mono (ach_snoc ih S.zero_mem) le_sup_left

/-- `k` stages lead from `S` to `T`. -/
def Grow (S T : Submodule ℚ Val) (k : ℕ) : Prop := S ≤ T ∧ ∀ c, Ach c S → Ach (c + k) T

theorem grow_refl (S : Submodule ℚ Val) : Grow S S 0 := ⟨le_rfl, fun c h => h⟩

theorem grow_trans {U : Submodule ℚ Val} {k l : ℕ} (h1 : Grow S T k) (h2 : Grow T U l) :
    Grow S U (k + l) :=
  ⟨h1.1.trans h2.1, fun c h => by rw [← add_assoc]; exact h2.2 _ (h1.2 c h)⟩

theorem grow_pad {k l : ℕ} (h : Grow S T k) (hkl : k ≤ l) : Grow S T l :=
  ⟨h.1, fun c hc => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hkl
    rw [← add_assoc]; exact ach_pad (h.2 c hc) n⟩

theorem grow_call {a : Val} (ha : a ∈ S) : Grow S (S ⊔ Submodule.span ℚ {hf a}) 1 :=
  ⟨le_sup_left, fun c h => ach_snoc h ha⟩

/-- `n` field calls at arguments known in advance. -/
theorem grow_calls (n : ℕ) (f : ℕ → Val) (hf' : ∀ i < n, f i ∈ S) :
    ∃ T, Grow S T n ∧ ∀ i < n, hf (f i) ∈ T := by
  induction n with
  | zero => exact ⟨S, grow_refl S, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨T, hT, hmem⟩ := ih fun i hi => hf' i (by omega)
    refine ⟨T ⊔ Submodule.span ℚ {hf (f n)}, grow_trans hT (grow_call (hT.1 (hf' n (by omega)))),
      fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact Submodule.mem_sup_left (hmem i hi)
    · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

/-- The bridge to the frozen definitions. -/
theorem hasOrder_of_ach {c p : ℕ} {b : Val} (h : Ach c S) (hb : b ∈ S)
    (hp : ∀ t : RTree, t.order ≤ p → b t = 1 / (t.density : ℝ)) :
    ∃ (A : Matrix (Fin c) (Fin c) ℚ) (β : Fin c → ℚ),
      IsExplicit (A.map (fun x : ℚ => (x : ℝ))) ∧
        HasOrder (A.map (fun x : ℚ => (x : ℝ))) (fun i => (β i : ℝ)) p := by
  obtain ⟨A, hA, hS⟩ := h
  obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hS hb)
  refine ⟨A, β, hA, fun t ht => ?_⟩
  rw [← hp t ht, ← hβ, elementaryWeight, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, Rat.smul_def]
  rfl

end RK9Growth.Up
