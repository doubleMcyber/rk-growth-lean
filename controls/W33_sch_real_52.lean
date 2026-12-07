import GrowLean.Up.Lift
/-! Wrong on purpose: `schS_le_real` with `52` in place of `53`. False at `p = 11025 = 105^2`: `schS p = 60775365 > 52 * 11025 * 105 + 51 * 11025 = 60758775`. Same proof. Expected: the final nlinarith fails. -/
namespace RK9Growth.Up
open RK9 RK9.RTree Polynomial

theorem w33_schS_le_real {p : ℕ} (hp : 1 ≤ p) :
    (schS p : ℝ) ≤ 52 * ((p : ℝ) * Real.sqrt p) + 51 * p := by
  obtain ⟨-, -, h3, h4⟩ := sch_facts hp
  have hs := schS_le hp
  have hq : 1 ≤ schQ p := by unfold schQ; omega
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hsq : Real.sqrt (p : ℝ) ^ 2 = p := Real.sq_sqrt hp0
  have hsq0 : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
  -- `m ≤ √p` and `q - 1 ≤ √p`
  have hm : (schM p : ℝ) ≤ Real.sqrt p := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg (schM p))]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by nlinarith : schM p ^ 2 ≤ p))
  have hq' : (schQ p : ℝ) ≤ Real.sqrt p + 1 := by
    have : ((schQ p - 1 : ℕ) : ℝ) ≤ Real.sqrt p := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg (schQ p - 1))]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by nlinarith : (schQ p - 1) ^ 2 ≤ p))
    rw [Nat.cast_sub hq, Nat.cast_one] at this
    linarith
  have hs' : (schS p : ℝ) ≤ 3 * p + 5 * p * schM p + 48 * p * schQ p := by exact_mod_cast hs
  have e1 : (p : ℝ) * schM p ≤ p * Real.sqrt p := mul_le_mul_of_nonneg_left hm hp0
  have e2 : (p : ℝ) * schQ p ≤ p * (Real.sqrt p + 1) := mul_le_mul_of_nonneg_left hq' hp0
  nlinarith

end RK9Growth.Up
