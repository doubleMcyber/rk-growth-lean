import GrowLean.Up.Lift
/-! Wrong on purpose: `reach_one` with `0` stages in place of `1`. False: `Ach 0 T` forces `T = ⊥` (the span of no stage vectors), so `Y = 0`, but `Y (node []) = ex (node []) = X`. Same proof. Expected: type mismatch at the stage count (`Ach (0 + 1)` against `Ach 0`). -/
namespace RK9Growth.Up
open RK9 RK9.RTree Polynomial

theorem w32_reach_one : Reach 1 0 := by
  obtain ⟨T, g, hT⟩ := grow_calls (S := ⊥) 1 (fun _ => 0) (fun _ _ => Submodule.zero_mem _)
  refine ⟨T, fun t => C (hf (0 : Val) t) * qmap X, g.2 0 ach_zero, ?_, ?_, ?_, ?_⟩
  · exact real_gen (hT 0 one_pos) X
  · intro u
    simp only [qmap, Polynomial.map_X]
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  · intro t ht
    have h1 := eq_leaf_of_order_le_one (t := t) (by omega)
    subst h1
    simp [qmap, hf_node, ex, RTree.density, RTree.densityList, order_leaf, orderList_nil']
  · intro u
    simp

end RK9Growth.Up
