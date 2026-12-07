import GrowLean.Up.Lift
/-! Wrong on purpose: `schS_sq_le` with `50^2` in place of `201^2`. False at `p = 10`: `schS 10 = 1646` and `1646^2 = 2709316 > 50^2 * 10^3 = 2500000`. Same proof. Expected: nlinarith fails at `(3 + 149 m)^2 ≤ 50^2 p`. -/
namespace RK9Growth.Up
open RK9 RK9.RTree Polynomial

theorem w30_schS_sq_le {p : ℕ} (hp : 1 ≤ p) : schS p ^ 2 ≤ 50 ^ 2 * p ^ 3 := by
  obtain ⟨h1, h2, h3, -⟩ := sch_facts hp
  have hq : 1 ≤ schQ p := by unfold schQ; omega
  have hm : schM p ≤ p := by nlinarith
  have hs : schS p ≤ p * (3 + 149 * schM p) := by
    have e1 : schQ p * (schQ p + 1) / 2 ≤ schQ p * schQ p := by
      apply Nat.div_le_of_le_mul
      nlinarith
    have e2 : schM p * (5 * p + 48 * (schQ p * schQ p)) ≤ schM p * (149 * p) :=
      Nat.mul_le_mul_left _ (by omega)
    unfold schS
    nlinarith
  have hk : (3 + 149 * schM p) ^ 2 ≤ 50 ^ 2 * p := by nlinarith
  calc schS p ^ 2 ≤ (p * (3 + 149 * schM p)) ^ 2 := Nat.pow_le_pow_left hs 2
    _ = p ^ 2 * (3 + 149 * schM p) ^ 2 := by ring
    _ ≤ p ^ 2 * (50 ^ 2 * p) := Nat.mul_le_mul_left _ hk
    _ = 50 ^ 2 * p ^ 3 := by ring

end RK9Growth.Up
