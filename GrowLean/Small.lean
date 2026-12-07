import GrowLean.Basic
import RK9.Sanity

/-!
# `a(1) = 1`, `a(2) = 2`, `a(3) = 3`, `a(4) = 4`

Axiom check: `#print axioms` for every theorem is at the end of the file; the build log
must show only `propext`, `Classical.choice` and `Quot.sound`.

Upper witnesses: Euler (1 stage, order 1), the explicit midpoint rule (2 stages, order 2),
Kutta's third-order method (3 stages, order 3) and classical RK4 (`RK9.Sanity.rk4Order4`).
Lower bound: `RK9Growth.Basic.le_of_mem_orderStages` (`p ≤ s`, the tall tree).
Order conditions are checked on the 8 canonical trees with at most 4 vertices
(`RK9.Sanity.keys_take8`); the other keys have more than 4 vertices (`RK9.Sanity.keys_drop8`).
-/

namespace RK9Growth.Small

open RK9 RK9.Check RK9Lower RK9Growth RK9Growth.Basic

/-- For `p ≤ 4` the order conditions reduce to the 8 trees with at most 4 vertices. -/
theorem hasOrder_of_take8 {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) (b : Fin s → ℝ) (p : ℕ)
    (hp : p ≤ 4)
    (h : ∀ k ∈ keys.take 8, k.order ≤ p → elementaryWeight A b (ofT0 k) = 1 / (k.density : ℝ)) :
    HasOrder A b p := by
  refine RK9.Sanity.hasOrder_of_keys A b p (by omega) ?_
  intro k hk hkp
  have hk' : k ∈ keys.take 8 ++ keys.drop 8 := by rw [List.take_append_drop]; exact hk
  rcases List.mem_append.1 hk' with hk' | hk'
  · exact h k hk' hkp
  · have h4 := of_decide_eq_true (List.all_eq_true.1 RK9.Sanity.keys_drop8 k hk')
    omega

/-! ## Witnesses -/

/-- Euler's method. -/
noncomputable def eulerA : Matrix (Fin 1) (Fin 1) ℝ := !![0]
noncomputable def eulerb : Fin 1 → ℝ := ![1]

/-- The explicit midpoint rule. -/
noncomputable def midA : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1/2, 0]
noncomputable def midb : Fin 2 → ℝ := ![0, 1]

/-- Kutta's third-order method. -/
noncomputable def kutta3A : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 1/2, 0, 0; -1, 2, 0]
noncomputable def kutta3b : Fin 3 → ℝ := ![1/6, 2/3, 1/6]

theorem euler_explicit : IsExplicit eulerA := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [eulerA]

theorem mid_explicit : IsExplicit midA := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [midA]

theorem kutta3_explicit : IsExplicit kutta3A := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [kutta3A]

theorem euler_order : HasOrder eulerA eulerb 1 := by
  refine hasOrder_of_take8 _ _ 1 (by norm_num) ?_
  intro k hk hkp
  rw [RK9.Sanity.keys_take8] at hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | (exfalso; revert hkp; decide)
    | (exfalso; simp [T0.order, T0.orderList] at hkp; done)
    | (simp [elementaryWeight, stageWeight, stageWeightList, ofT0, ofT0L, T0.density,
        T0.densityList, T0.orderList, T0.order, Fin.sum_univ_one, Fin.sum_univ_succ, eulerA, eulerb] <;> norm_num)

theorem mid_order : HasOrder midA midb 2 := by
  refine hasOrder_of_take8 _ _ 2 (by norm_num) ?_
  intro k hk hkp
  rw [RK9.Sanity.keys_take8] at hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | (exfalso; revert hkp; decide)
    | (exfalso; simp [T0.order, T0.orderList] at hkp; done)
    | (simp [elementaryWeight, stageWeight, stageWeightList, ofT0, ofT0L, T0.density,
        T0.densityList, T0.orderList, T0.order, Fin.sum_univ_two, midA, midb] <;> norm_num)

theorem kutta3_order : HasOrder kutta3A kutta3b 3 := by
  refine hasOrder_of_take8 _ _ 3 (by norm_num) ?_
  intro k hk hkp
  rw [RK9.Sanity.keys_take8] at hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | (exfalso; revert hkp; decide)
    | (exfalso; simp [T0.order, T0.orderList] at hkp; done)
    | (simp [elementaryWeight, stageWeight, stageWeightList, ofT0, ofT0L, T0.density,
        T0.densityList, T0.orderList, T0.order, Fin.sum_univ_three, kutta3A, kutta3b] <;>
        norm_num)

/-! ## The values -/

theorem isLeast_one : IsLeast (OrderStages 1) 1 :=
  ⟨⟨eulerA, eulerb, euler_explicit, euler_order⟩, fun _ hs => le_of_mem_orderStages hs⟩

theorem isLeast_two : IsLeast (OrderStages 2) 2 :=
  ⟨⟨midA, midb, mid_explicit, mid_order⟩, fun _ hs => le_of_mem_orderStages hs⟩

theorem isLeast_three : IsLeast (OrderStages 3) 3 :=
  ⟨⟨kutta3A, kutta3b, kutta3_explicit, kutta3_order⟩, fun _ hs => le_of_mem_orderStages hs⟩

theorem isLeast_four : IsLeast (OrderStages 4) 4 :=
  ⟨⟨rk4A, rk4b, RK9.Sanity.rk4Order4.1, RK9.Sanity.rk4Order4.2⟩,
    fun _ hs => le_of_mem_orderStages hs⟩

theorem smallValues : SmallValuesClaim := ⟨isLeast_one, isLeast_two, isLeast_three, isLeast_four⟩

theorem a_one : a 1 = 1 := a_eq_of_isLeast isLeast_one
theorem a_two : a 2 = 2 := a_eq_of_isLeast isLeast_two
theorem a_three : a 3 = 3 := a_eq_of_isLeast isLeast_three
theorem a_four : a 4 = 4 := a_eq_of_isLeast isLeast_four

end RK9Growth.Small

#print axioms RK9Growth.Small.hasOrder_of_take8
#print axioms RK9Growth.Small.euler_order
#print axioms RK9Growth.Small.mid_order
#print axioms RK9Growth.Small.kutta3_order
#print axioms RK9Growth.Small.smallValues
#print axioms RK9Growth.Small.a_one
#print axioms RK9Growth.Small.a_two
#print axioms RK9Growth.Small.a_three
#print axioms RK9Growth.Small.a_four
#print axioms RK9Growth.Small.euler_explicit
#print axioms RK9Growth.Small.mid_explicit
#print axioms RK9Growth.Small.kutta3_explicit
#print axioms RK9Growth.Small.isLeast_one
#print axioms RK9Growth.Small.isLeast_two
#print axioms RK9Growth.Small.isLeast_three
#print axioms RK9Growth.Small.isLeast_four
