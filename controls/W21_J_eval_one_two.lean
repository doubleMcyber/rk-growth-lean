import GrowLean.Profiles
/-! Wrong on purpose: `J_eval_one` with a factor 2 on the integral. False at f = 1
(J 1 = X, so (J 1)(1) = 1, while 2 ∫_0^1 1 = 2). Same proof as `RK9Growth.Profiles.J_eval_one`.
Expected: linarith fails on `∫ f = 2 ∫ f`. -/
open Polynomial RK9Growth.Profiles
theorem w21 (f : ℝ[X]) : (J f).eval 1 = 2 * ∫ x in (0 : ℝ)..1, f.eval x := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun x => (J f).eval x) (f' := fun x => f.eval x)
    (fun x _ => by simpa [derivative_J] using (J f).hasDerivAt x)
    (f.continuous.intervalIntegrable 0 1)
  rw [J_eval_zero, sub_zero] at h
  linarith
