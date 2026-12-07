import GrowLean.Up.Lift
/-! Wrong on purpose: `cost_le` with `r * r` in place of `24 * (r * r)`. False at `r = 2`, `D = 0`: `cost 0 2 = 10 > 4`. Same proof. Expected: nlinarith fails in the `r ≥ 2` step. -/
namespace RK9Growth.Up
open RK9 RK9.RTree Polynomial

theorem w31_cost_le (r : ℕ) : ∀ D, cost D r ≤ 2 * D + 1 * (r * r) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro D
  by_cases h : r ≤ 1
  · rw [cost, dif_pos h]; omega
  rw [cost_succ_succ h]
  have h1 := ih (r / 2) (by omega) (r * r)
  have h2 := ih (r - r / 2) (by omega) (2 * r * r)
  have h3 := div_mul_two_le D r
  have hrbc : r = r / 2 + (r - r / 2) := by omega
  have hbc : r / 2 ≤ r - r / 2 := by omega
  have hcb : r - r / 2 ≤ r / 2 + 1 := by omega
  have hb1 : 1 ≤ r / 2 := by omega
  generalize r - r / 2 = c at *
  generalize r / 2 = b at *
  subst hrbc
  have p1 : b * b ≤ b * c := Nat.mul_le_mul_left b hbc
  have p2 : c * c ≤ c * (b + 1) := Nat.mul_le_mul_left c hcb
  have p3 : c ≤ b * c := Nat.le_mul_of_pos_left c hb1
  nlinarith [p1, p2, p3, h1, h2, h3]

end RK9Growth.Up
