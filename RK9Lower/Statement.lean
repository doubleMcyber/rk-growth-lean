import RK9.Statement

/-!
# The lower bound: no explicit 12-stage Runge-Kutta method has order 9 (statement only)

This file states the lower half of `a(9) = 13` (OEIS A187102) with the definitions frozen in
`RK9/Statement.lean` (`RK9.IsExplicit`, `RK9.HasOrder`, `RK9.MainClaim`), which it imports
unchanged. It contains no proofs and no axioms. Every claim is a `def` of a `Prop`.

* `LowerClaim`: no real explicit 12-stage tableau satisfies all order conditions for rooted
  trees with at most 9 vertices. This is the open target.
* `LowerClaimLe`: the same for every stage count `s ≤ 12`. `RK9Lower.Pad.lowerClaimLe_of_lowerClaim`
  proves `LowerClaim → LowerClaimLe` (pad with unused stages).
* `OrderStages p`: the set of stage counts `s` for which an explicit real `s`-stage method of
  order `p` exists. `A187102NineClaim : IsLeast (OrderStages 9) 13`, that is, `a(9) = 13`.
  `RK9Lower.Pad.a187102Nine_of_main_lower` proves `MainClaim → LowerClaim → A187102NineClaim`.
-/

namespace RK9Lower

open RK9

/-- No explicit Runge-Kutta method with 12 stages and real coefficients satisfies every order
condition for rooted trees with at most 9 vertices. -/
def LowerClaim : Prop :=
  ∀ (A : Matrix (Fin 12) (Fin 12) ℝ) (b : Fin 12 → ℝ), IsExplicit A → ¬ HasOrder A b 9

/-- No explicit Runge-Kutta method with at most 12 stages and real coefficients has order 9. -/
def LowerClaimLe : Prop :=
  ∀ s : ℕ, s ≤ 12 →
    ∀ (A : Matrix (Fin s) (Fin s) ℝ) (b : Fin s → ℝ), IsExplicit A → ¬ HasOrder A b 9

/-- Stage counts `s` admitting an explicit `s`-stage method with real coefficients of order `p`. -/
def OrderStages (p : ℕ) : Set ℕ :=
  {s | ∃ (A : Matrix (Fin s) (Fin s) ℝ) (b : Fin s → ℝ), IsExplicit A ∧ HasOrder A b p}

/-- `a(9) = 13` in OEIS A187102: 13 is the least number of stages of an explicit real
Runge-Kutta method of order 9. -/
def A187102NineClaim : Prop := IsLeast (OrderStages 9) 13

end RK9Lower
