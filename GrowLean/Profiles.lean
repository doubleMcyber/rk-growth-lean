import Mathlib
import GrowLean.Statement

/-!
# L1: tree profiles and separation (GROWTH_P32_PROOF.md sections 2 and 4)

A profile is a pair `(v, f)` of a stage vector and a polynomial. The profile of a rooted tree `t`
with `n` vertices is `(Φ(t), (n / γ(t)) z^(n-1))`. `profSp A m` is the span of the profiles of the
trees with at most `m` vertices and `defSp A m` the stage vectors `v` with `(v, 0) ∈ profSp A m`
(the defect space `D_{m-1}` of the written proof).

* `intOp` (`(v, f) ↦ (A v, J f)`) and `nodeOp` (`(v, f) ↦ (c v, z f)`) raise the tree order by one.
* `evalProf_mem`: `(f(c), f) ∈ profSp A m` for `deg f < m`.
* `orderFun_eq_zero`: for a method of order `p`, `b·v = ∫_0^1 f` on `profSp A p`.
* `separation`: for `2j + 1 ≤ p`, `deg f ≤ j` and `f(c) ∈ defSp A (j+1)` imply `f = 0`.
-/

namespace RK9Growth.Profiles

open RK9 RK9.RTree Polynomial Module

/-! ## Tree facts (restated from `RK9Lower.Words`/`Defect`, which this library does not build) -/

theorem order_pos' (t : RTree) : 0 < t.order := by
  cases t with
  | node ts => rw [RTree.order]; exact Nat.succ_pos _

mutual
theorem density_pos' : ∀ t : RTree, 0 < t.density
  | .node ts => by
    rw [RTree.density]
    exact Nat.mul_pos (Nat.succ_pos _) (densityList_pos' ts)
theorem densityList_pos' : ∀ ts : List RTree, 0 < RTree.densityList ts
  | [] => by rw [RTree.densityList]; exact Nat.one_pos
  | t :: ts => by
    rw [RTree.densityList]
    exact Nat.mul_pos (density_pos' t) (densityList_pos' ts)
end

/-- Add a leaf child at the root. -/
def addLeaf : RTree → RTree
  | node ts => node (node [] :: ts)

theorem order_addLeaf (t : RTree) : (addLeaf t).order = t.order + 1 := by
  cases t with
  | node ts => simp only [addLeaf, RTree.order, RTree.orderList]; omega

theorem density_addLeaf (t : RTree) :
    (addLeaf t).density * t.order = (t.order + 1) * t.density := by
  cases t with
  | node ts =>
    simp only [addLeaf, RTree.order, RTree.orderList, RTree.density, RTree.densityList]; ring

theorem order_single (t : RTree) : (node [t]).order = t.order + 1 := by
  simp only [RTree.order, RTree.orderList]

theorem density_single (t : RTree) : (node [t]).density = (t.order + 1) * t.density := by
  simp only [RTree.orderList, RTree.density, RTree.densityList]; ring

section Stage

variable {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ)

/-- The nodes `c = A 1`. -/
def nodes : Fin s → ℝ := fun i => ∑ j, A i j

theorem stageWeight_leaf (i : Fin s) : stageWeight A (node []) i = 1 := by
  simp [stageWeight, stageWeightList]

theorem stageWeight_addLeaf (t : RTree) (i : Fin s) :
    stageWeight A (addLeaf t) i = nodes A i * stageWeight A t i := by
  cases t with
  | node ts => simp [addLeaf, stageWeight, stageWeightList, nodes]

theorem stageWeight_single (t : RTree) (i : Fin s) :
    stageWeight A (node [t]) i = ∑ j, A i j * stageWeight A t j := by
  simp [stageWeight, stageWeightList]

end Stage

/-! ## Integration of polynomials -/

/-- `J f (z) = ∫_0^z f`, defined on monomials. -/
noncomputable def J : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  Polynomial.lsum fun n => (1 / ((n : ℝ) + 1)) • Polynomial.monomial (n + 1)

theorem J_monomial (n : ℕ) (a : ℝ) :
    J (monomial n a) = monomial (n + 1) (a / ((n : ℝ) + 1)) := by
  rw [J, Polynomial.lsum_apply, sum_monomial_index]
  · rw [LinearMap.smul_apply, smul_monomial, smul_eq_mul]
    congr 1
    ring
  · simp

theorem J_C_mul_X_pow (n : ℕ) (a : ℝ) :
    J (C a * X ^ n) = C (a / ((n : ℝ) + 1)) * X ^ (n + 1) := by
  rw [C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial, J_monomial]

theorem derivative_J (f : ℝ[X]) : derivative (J f) = f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, derivative_add, hp, hq]
  | monomial n a =>
    rw [J_monomial, derivative_monomial]
    simp only [Nat.add_sub_cancel]
    congr 1
    have : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp

theorem J_eval_zero (f : ℝ[X]) : (J f).eval 0 = 0 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, eval_add, hp, hq, add_zero]
  | monomial n a => simp [J_monomial]

/-- `J (f') = f - f(0)`. -/
theorem J_derivative (f : ℝ[X]) : J (derivative f) = f - C (f.eval 0) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [derivative_add, map_add, hp, hq, eval_add, C_add]
    ring
  | monomial n a =>
    rcases n with _ | m
    · simp
    · rw [derivative_monomial, J_monomial]
      simp only [Nat.add_sub_cancel, eval_monomial, zero_pow (Nat.succ_ne_zero m), mul_zero,
        C_0, sub_zero]
      congr 1
      have : ((m : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp

theorem J_mem_degreeLT {m : ℕ} {f : ℝ[X]} (hf : f ∈ degreeLT ℝ m) : J f ∈ degreeLT ℝ (m + 1) := by
  have : (degreeLT ℝ m).map J ≤ degreeLT ℝ (m + 1) := by
    rw [degreeLT_eq_span_X_pow, Submodule.map_span_le]
    intro g hg
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hg
    obtain ⟨k, hk, rfl⟩ := hg
    have e : J (X ^ k) = C (1 / ((k : ℝ) + 1)) * X ^ (k + 1) := by
      rw [← J_C_mul_X_pow, C_1, one_mul]
    rw [e, mem_degreeLT]
    refine (degree_C_mul_X_pow_le _ _).trans_lt ?_
    exact_mod_cast (show k + 1 < m + 1 by omega)
  exact this (Submodule.mem_map_of_mem hf)

/-- `(J f)(1) = ∫_0^1 f`. -/
theorem J_eval_one (f : ℝ[X]) : (J f).eval 1 = ∫ x in (0 : ℝ)..1, f.eval x := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun x => (J f).eval x) (f' := fun x => f.eval x)
    (fun x _ => by simpa [derivative_J] using (J f).hasDerivAt x)
    (f.continuous.intervalIntegrable 0 1)
  rw [h, J_eval_zero, sub_zero]

/-- `∫_0^1 f² > 0` for a nonzero real polynomial. -/
theorem integral_sq_pos {f : ℝ[X]} (hf : f ≠ 0) : 0 < ∫ x in (0 : ℝ)..1, (f.eval x) ^ 2 := by
  have hc : Continuous fun x => (f.eval x) ^ 2 := f.continuous.pow 2
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => sq_nonneg (f.eval x)) (hc.intervalIntegrable 0 1)]
  refine ⟨zero_lt_one, ?_⟩
  have hfin : ((f.roots.toFinset : Finset ℝ) : Set ℝ).Finite := Finset.finite_toSet _
  have hsub : Set.Ioc (0 : ℝ) 1 \ (f.roots.toFinset : Set ℝ) ⊆
      Function.support (fun x => (f.eval x) ^ 2) ∩ Set.Ioc 0 1 := by
    rintro x ⟨hx1, hx2⟩
    refine ⟨?_, hx1⟩
    rw [Function.mem_support]
    intro h
    apply hx2
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hf, IsRoot.def]
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h
  calc (0 : ENNReal) < MeasureTheory.volume (Set.Ioc (0 : ℝ) 1 \ (f.roots.toFinset : Set ℝ)) := by
        rw [MeasureTheory.measure_sdiff_null (hfin.measure_zero _), Real.volume_Ioc]
        norm_num
    _ ≤ _ := MeasureTheory.measure_mono hsub

/-! ## Profiles -/

section Prof

variable {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ)

/-- Stage vector together with a polynomial. -/
abbrev Prof (s : ℕ) := (Fin s → ℝ) × ℝ[X]

/-- `|t| / γ(t)`. -/
noncomputable def coef (t : RTree) : ℝ := (t.order : ℝ) / (t.density : ℝ)

/-- The profile `(Φ(t), (|t|/γ(t)) z^(|t|-1))` of a tree. -/
noncomputable def prof (t : RTree) : Prof s :=
  (stageWeight A t, C (coef t) * X ^ (t.order - 1))

/-- `(v, f) ↦ (A v, J f)`. -/
noncomputable def intOp : Prof s →ₗ[ℝ] Prof s := LinearMap.prodMap A.mulVecLin J

/-- `(v, f) ↦ (c v, z f)`. -/
noncomputable def nodeOp : Prof s →ₗ[ℝ] Prof s :=
  LinearMap.prodMap (Matrix.diagonal (nodes A)).mulVecLin (LinearMap.mulLeft ℝ X)

theorem prof_leaf : prof A (node []) = ((fun _ => 1), 1) := by
  refine Prod.ext (funext fun i => stageWeight_leaf A i) ?_
  simp [prof, coef, RTree.order, RTree.orderList, RTree.density, RTree.densityList]

theorem intOp_prof (t : RTree) : intOp A (prof A t) = prof A (node [t]) := by
  refine Prod.ext (funext fun i => ?_) ?_
  · simp only [intOp, prof, LinearMap.prodMap_apply, Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct]
    rw [stageWeight_single]
  · obtain ⟨m, hm⟩ : ∃ m, t.order = m + 1 := ⟨t.order - 1, by have := order_pos' t; omega⟩
    have hg : (t.density : ℝ) ≠ 0 := by exact_mod_cast (density_pos' t).ne'
    have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
    simp only [intOp, prof, LinearMap.prodMap_apply, coef, order_single, density_single, hm,
      Nat.add_sub_cancel, J_C_mul_X_pow]
    congr 2
    push_cast
    field_simp

theorem nodeOp_prof (t : RTree) : nodeOp A (prof A t) = prof A (addLeaf t) := by
  refine Prod.ext (funext fun i => ?_) ?_
  · simp only [nodeOp, prof, LinearMap.prodMap_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_diagonal]
    rw [stageWeight_addLeaf]
  · obtain ⟨m, hm⟩ : ∃ m, t.order = m + 1 := ⟨t.order - 1, by have := order_pos' t; omega⟩
    have hd := density_addLeaf t
    have hg : (t.density : ℝ) ≠ 0 := by exact_mod_cast (density_pos' t).ne'
    have hg' : ((addLeaf t).density : ℝ) ≠ 0 := by exact_mod_cast (density_pos' _).ne'
    simp only [nodeOp, prof, LinearMap.prodMap_apply, LinearMap.mulLeft_apply, coef,
      order_addLeaf, hm, Nat.add_sub_cancel, C_mul_X_pow_eq_monomial, X_mul_monomial]
    rw [hm] at hd
    congr 1
    rw [div_eq_div_iff hg hg']
    have hd' : ((addLeaf t).density : ℝ) * ((m : ℝ) + 1) = ((m : ℝ) + 1 + 1) * t.density := by
      exact_mod_cast hd
    push_cast
    linear_combination hd'

/-- Span of the profiles of the trees with at most `m` vertices. -/
noncomputable def profSp (m : ℕ) : Submodule ℝ (Prof s) :=
  Submodule.span ℝ (prof A '' {t | t.order ≤ m})

/-- Stage vectors `v` with `(v, 0) ∈ profSp A m`: the defect space `D_{m-1}`. -/
noncomputable def defSp (m : ℕ) : Submodule ℝ (Fin s → ℝ) :=
  (profSp A m).comap (LinearMap.inl ℝ (Fin s → ℝ) ℝ[X])

theorem mem_defSp {m : ℕ} {v : Fin s → ℝ} : v ∈ defSp A m ↔ (v, (0 : ℝ[X])) ∈ profSp A m :=
  Iff.rfl

theorem profSp_mono {m m' : ℕ} (h : m ≤ m') : profSp A m ≤ profSp A m' :=
  Submodule.span_mono (Set.image_mono fun _ (ht : _ ≤ m) => ht.trans h)

theorem defSp_mono {m m' : ℕ} (h : m ≤ m') : defSp A m ≤ defSp A m' :=
  Submodule.comap_mono (profSp_mono A h)

theorem map_profSp_le (F : Prof s →ₗ[ℝ] Prof s) {m m' : ℕ}
    (h : ∀ t : RTree, t.order ≤ m → F (prof A t) ∈ profSp A m') :
    (profSp A m).map F ≤ profSp A m' := by
  rw [profSp, Submodule.map_span_le]
  rintro _ ⟨t, ht, rfl⟩
  exact h t ht

theorem prof_mem {m : ℕ} {t : RTree} (ht : t.order ≤ m) : prof A t ∈ profSp A m :=
  Submodule.subset_span ⟨t, ht, rfl⟩

theorem intOp_mem {m : ℕ} {x : Prof s} (hx : x ∈ profSp A m) : intOp A x ∈ profSp A (m + 1) := by
  refine map_profSp_le A (intOp A) (fun t ht => ?_) (Submodule.mem_map_of_mem hx)
  rw [intOp_prof]
  exact prof_mem A (by rw [order_single]; omega)

theorem nodeOp_mem {m : ℕ} {x : Prof s} (hx : x ∈ profSp A m) :
    nodeOp A x ∈ profSp A (m + 1) := by
  refine map_profSp_le A (nodeOp A) (fun t ht => ?_) (Submodule.mem_map_of_mem hx)
  rw [nodeOp_prof]
  exact prof_mem A (by rw [order_addLeaf]; omega)

theorem leafPow_mem (k : ℕ) : ((fun i => nodes A i ^ k), (X ^ k : ℝ[X])) ∈ profSp A (k + 1) := by
  induction k with
  | zero =>
    have h := prof_mem A (m := 1) (t := node []) (by simp [RTree.order, RTree.orderList])
    rw [prof_leaf] at h
    simpa using h
  | succ k ih =>
    have h := nodeOp_mem A ih
    have e : nodeOp A ((fun i => nodes A i ^ k), (X ^ k : ℝ[X])) =
        ((fun i => nodes A i ^ (k + 1)), (X ^ (k + 1) : ℝ[X])) := by
      refine Prod.ext (funext fun i => ?_) ?_
      · simp only [nodeOp, LinearMap.prodMap_apply, Matrix.mulVecLin_apply,
          Matrix.mulVec_diagonal]
        ring
      · simp only [nodeOp, LinearMap.prodMap_apply, LinearMap.mulLeft_apply]
        ring
    rwa [e] at h

/-- `f ↦ (f(c), f)`. -/
noncomputable def evalProf : ℝ[X] →ₗ[ℝ] Prof s :=
  LinearMap.prod (LinearMap.pi fun i => Polynomial.leval (nodes A i)) LinearMap.id

theorem evalProf_apply (f : ℝ[X]) :
    evalProf A f = ((fun i => f.eval (nodes A i)), f) := rfl

theorem evalProf_mem {m : ℕ} {f : ℝ[X]} (hf : f ∈ degreeLT ℝ m) : evalProf A f ∈ profSp A m := by
  have : (degreeLT ℝ m).map (evalProf A) ≤ profSp A m := by
    rw [degreeLT_eq_span_X_pow, Submodule.map_span_le]
    intro g hg
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hg
    obtain ⟨k, hk, rfl⟩ := hg
    have e : evalProf A (X ^ k) = ((fun i => nodes A i ^ k), (X ^ k : ℝ[X])) := by
      rw [evalProf_apply]
      simp
    rw [e]
    exact profSp_mono A (by omega) (leafPow_mem A k)
  exact this (Submodule.mem_map_of_mem hf)

/-- `(v, f) ↦ (g(c) v, g f)`. -/
noncomputable def mulProf (g : ℝ[X]) : Prof s →ₗ[ℝ] Prof s :=
  LinearMap.prodMap (Matrix.diagonal fun i => g.eval (nodes A i)).mulVecLin
    (LinearMap.mulLeft ℝ g)

theorem mulProf_apply (g : ℝ[X]) (v : Fin s → ℝ) (f : ℝ[X]) :
    mulProf A g (v, f) = ((fun i => g.eval (nodes A i) * v i), g * f) := by
  refine Prod.ext (funext fun i => ?_) rfl
  simp [mulProf, Matrix.mulVec_diagonal]

theorem mulProf_X_pow_mem (k : ℕ) {m : ℕ} {x : Prof s} (hx : x ∈ profSp A m) :
    mulProf A (X ^ k) x ∈ profSp A (m + k) := by
  induction k with
  | zero =>
    obtain ⟨v, f⟩ := x
    rw [mulProf_apply]
    simpa using hx
  | succ k ih =>
    obtain ⟨v, f⟩ := x
    have h := nodeOp_mem A ih
    rw [mulProf_apply] at h ⊢
    have e : nodeOp A ((fun i => (X ^ k : ℝ[X]).eval (nodes A i) * v i), X ^ k * f) =
        ((fun i => (X ^ (k + 1) : ℝ[X]).eval (nodes A i) * v i), X ^ (k + 1) * f) := by
      refine Prod.ext (funext fun i => ?_) ?_
      · simp only [nodeOp, LinearMap.prodMap_apply, Matrix.mulVecLin_apply,
          Matrix.mulVec_diagonal, eval_pow, eval_X]
        ring
      · simp only [nodeOp, LinearMap.prodMap_apply, LinearMap.mulLeft_apply]
        ring
    rw [e] at h
    rwa [← add_assoc]

theorem mulProf_mem {e m : ℕ} {g : ℝ[X]} (hg : g ∈ degreeLT ℝ (e + 1)) {x : Prof s}
    (hx : x ∈ profSp A m) : mulProf A g x ∈ profSp A (m + e) := by
  rw [degreeLT_eq_span_X_pow] at hg
  induction hg using Submodule.span_induction with
  | mem g hg =>
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hg
    obtain ⟨k, hk, rfl⟩ := hg
    exact profSp_mono A (by omega) (mulProf_X_pow_mem A k hx)
  | zero =>
    obtain ⟨v, f⟩ := x
    rw [mulProf_apply]
    convert (profSp A (m + e)).zero_mem using 1
    refine Prod.ext (funext fun i => ?_) ?_ <;> simp
  | add g h _ _ hg hh =>
    obtain ⟨v, f⟩ := x
    rw [mulProf_apply] at hg hh ⊢
    have := Submodule.add_mem _ hg hh
    convert this using 1
    refine Prod.ext (funext fun i => ?_) ?_
    · simp only [eval_add, Prod.fst_add, Pi.add_apply]; ring
    · simp only [Prod.snd_add]; ring
  | smul a g _ hg =>
    obtain ⟨v, f⟩ := x
    rw [mulProf_apply] at hg ⊢
    have := Submodule.smul_mem _ a hg
    convert this using 1
    refine Prod.ext (funext fun i => ?_) ?_
    · simp only [eval_smul, smul_eq_mul, Prod.smul_fst, Pi.smul_apply]; ring
    · simp only [Prod.smul_snd, smul_mul_assoc]

/-- The order functional `(v, f) ↦ b·v - ∫_0^1 f`. -/
noncomputable def orderFun (b : Fin s → ℝ) : Prof s →ₗ[ℝ] ℝ :=
  LinearMap.coprod (∑ i, b i • LinearMap.proj i) (-((Polynomial.leval (1 : ℝ)).comp J))

theorem orderFun_apply (b : Fin s → ℝ) (v : Fin s → ℝ) (f : ℝ[X]) :
    orderFun b (v, f) = ∑ i, b i * v i - (J f).eval 1 := by
  simp [orderFun, LinearMap.coprod_apply, sub_eq_add_neg]

theorem orderFun_prof {b : Fin s → ℝ} {p : ℕ} (hA : HasOrder A b p) {t : RTree}
    (ht : t.order ≤ p) : orderFun b (prof A t) = 0 := by
  rw [prof, orderFun_apply]
  have h := hA t ht
  rw [elementaryWeight] at h
  rw [h]
  obtain ⟨m, hm⟩ : ∃ m, t.order = m + 1 := ⟨t.order - 1, by have := order_pos' t; omega⟩
  have hg : (t.density : ℝ) ≠ 0 := by exact_mod_cast (density_pos' t).ne'
  have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [coef, hm, Nat.add_sub_cancel, J_C_mul_X_pow]
  simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
  push_cast
  field_simp
  ring

theorem orderFun_eq_zero {b : Fin s → ℝ} {p : ℕ} (hA : HasOrder A b p) {x : Prof s}
    (hx : x ∈ profSp A p) : orderFun b x = 0 := by
  have : profSp A p ≤ LinearMap.ker (orderFun b) := by
    rw [profSp, Submodule.span_le]
    rintro _ ⟨t, ht, rfl⟩
    exact orderFun_prof A hA ht
  exact this hx

/-- Separation (section 4): for `2j + 1 ≤ p`, a polynomial of degree at most `j` whose node
values lie in `D_j` vanishes. -/
theorem separation {b : Fin s → ℝ} {p j : ℕ} (hA : HasOrder A b p) (hj : 2 * j + 1 ≤ p)
    {f : ℝ[X]} (hf : f ∈ degreeLT ℝ (j + 1))
    (hU : (fun i => f.eval (nodes A i)) ∈ defSp A (j + 1)) : f = 0 := by
  have h1 := evalProf_mem A hf
  have h2 : ((fun i => f.eval (nodes A i)), (0 : ℝ[X])) ∈ profSp A (j + 1) := hU
  have h3 : ((0 : Fin s → ℝ), f) ∈ profSp A (j + 1) := by
    have := Submodule.sub_mem _ h1 h2
    rw [evalProf_apply] at this
    simpa using this
  have h4 := mulProf_mem A hf h3
  rw [mulProf_apply] at h4
  have h5 := orderFun_eq_zero A hA (profSp_mono A (by omega) h4)
  rw [orderFun_apply] at h5
  have h5' : (J (f * f)).eval 1 = 0 := by simpa using h5
  by_contra hne
  have hpos := integral_sq_pos hne
  rw [J_eval_one] at h5'
  simp only [← sq, eval_pow] at h5'
  linarith

/-! ## Containments of the local theorem (U = D_j, W = D_{j+1}) -/

theorem defSp_A_mem {m : ℕ} {v : Fin s → ℝ} (hv : v ∈ defSp A m) :
    A.mulVec v ∈ defSp A (m + 1) := by
  rw [mem_defSp] at hv ⊢
  have h := intOp_mem A hv
  simpa [intOp] using h

theorem defSp_C_mem {m : ℕ} {v : Fin s → ℝ} (hv : v ∈ defSp A m) :
    (fun i => nodes A i * v i) ∈ defSp A (m + 1) := by
  rw [mem_defSp] at hv ⊢
  have h := nodeOp_mem A hv
  have e : nodeOp A (v, 0) = ((fun i => nodes A i * v i), (0 : ℝ[X])) :=
    Prod.ext (funext fun i => by simp [nodeOp, Matrix.mulVec_diagonal]) (by simp [nodeOp])
  rwa [e] at h

theorem defSp_J_mem {j : ℕ} {f : ℝ[X]} (hf : f ∈ degreeLT ℝ (j + 1)) :
    (fun i => (J f).eval (nodes A i)) - A.mulVec (fun i => f.eval (nodes A i)) ∈
      defSp A (j + 2) := by
  rw [mem_defSp]
  have h1 := intOp_mem A (evalProf_mem A hf)
  have h2 := evalProf_mem A (J_mem_degreeLT hf)
  have := Submodule.sub_mem _ h2 h1
  rw [evalProf_apply, evalProf_apply] at this
  simpa [intOp] using this

end Prof

end RK9Growth.Profiles

#print axioms RK9Growth.Profiles.J_derivative
#print axioms RK9Growth.Profiles.J_eval_one
#print axioms RK9Growth.Profiles.integral_sq_pos
#print axioms RK9Growth.Profiles.evalProf_mem
#print axioms RK9Growth.Profiles.mulProf_mem
#print axioms RK9Growth.Profiles.orderFun_eq_zero
#print axioms RK9Growth.Profiles.separation
#print axioms RK9Growth.Profiles.defSp_A_mem
#print axioms RK9Growth.Profiles.defSp_C_mem
#print axioms RK9Growth.Profiles.defSp_J_mem
#print axioms RK9Growth.Profiles.order_pos'
#print axioms RK9Growth.Profiles.density_pos'
#print axioms RK9Growth.Profiles.densityList_pos'
#print axioms RK9Growth.Profiles.order_addLeaf
#print axioms RK9Growth.Profiles.density_addLeaf
#print axioms RK9Growth.Profiles.order_single
#print axioms RK9Growth.Profiles.density_single
#print axioms RK9Growth.Profiles.stageWeight_leaf
#print axioms RK9Growth.Profiles.stageWeight_addLeaf
#print axioms RK9Growth.Profiles.stageWeight_single
#print axioms RK9Growth.Profiles.J_monomial
#print axioms RK9Growth.Profiles.J_C_mul_X_pow
#print axioms RK9Growth.Profiles.derivative_J
#print axioms RK9Growth.Profiles.J_eval_zero
#print axioms RK9Growth.Profiles.J_mem_degreeLT
#print axioms RK9Growth.Profiles.prof_leaf
#print axioms RK9Growth.Profiles.intOp_prof
#print axioms RK9Growth.Profiles.nodeOp_prof
#print axioms RK9Growth.Profiles.mem_defSp
#print axioms RK9Growth.Profiles.profSp_mono
#print axioms RK9Growth.Profiles.defSp_mono
#print axioms RK9Growth.Profiles.map_profSp_le
#print axioms RK9Growth.Profiles.prof_mem
#print axioms RK9Growth.Profiles.intOp_mem
#print axioms RK9Growth.Profiles.nodeOp_mem
#print axioms RK9Growth.Profiles.leafPow_mem
#print axioms RK9Growth.Profiles.evalProf_apply
#print axioms RK9Growth.Profiles.mulProf_apply
#print axioms RK9Growth.Profiles.mulProf_X_pow_mem
#print axioms RK9Growth.Profiles.orderFun_apply
#print axioms RK9Growth.Profiles.orderFun_prof
