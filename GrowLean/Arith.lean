import GrowLean.Basic

/-!
# L5: the arithmetic of the lower bound (GROWTH_P32_PROOF.md section 4)

* `sum_sqrt_ge`: `∑_{j<d} √(j+1) ≥ (2/3) d √d` (comparison with the integral of `√x`, by
  induction).
* `finite_of_increments`: if `D 0 ≤ D 1 ≤ ...` are natural numbers with `D d ≤ s` and every
  increment `g_j = D (j+1) - D j` with `j < d` satisfies the local theorem
  `j + 1 ≤ 4 (2 g_j + 3) (g_j + 1)`, then `s ≥ (2/(3√8)) d^{3/2} - 5d/4`.
* `lowerInt_of_finite`, `lower_of_finite`: the integer form `p^3 ≤ 576 s^2` (`p ≥ 256`) and the
  `ε` form of `liminf a(p)/p^{3/2} ≥ 1/12` follow from `GrowthLowerFiniteClaim`.
-/

namespace RK9Growth.Arith

open RK9 RK9Lower RK9Growth RK9Growth.Basic Finset

/-- One step of the integral comparison: `(2/3)(n+1)√(n+1) ≤ (2/3) n √n + √(n+1)`. -/
theorem sqrt_step (n : ℕ) :
    (2 / 3 : ℝ) * (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) ≤
      (2 / 3) * ((n : ℝ) * Real.sqrt n) + Real.sqrt ((n : ℝ) + 1) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set x := Real.sqrt (n : ℝ) with hx
  set y := Real.sqrt ((n : ℝ) + 1) with hy
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hx2 : x ^ 2 = n := Real.sq_sqrt hn
  have hy2 : y ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by linarith)
  -- equivalent to `(2 n - 1) y ≤ 2 n x`
  suffices h : (2 * (n : ℝ) - 1) * y ≤ 2 * (n : ℝ) * x by nlinarith
  rcases le_or_gt (2 * (n : ℝ) - 1) 0 with h1 | h1
  · nlinarith
  · by_contra hc
    push_neg at hc
    have hb : 0 ≤ 2 * (n : ℝ) * x := by positivity
    have hsq := mul_self_lt_mul_self hb hc
    have e1 : (2 * (n : ℝ) - 1) * y * ((2 * (n : ℝ) - 1) * y) =
        (2 * (n : ℝ) - 1) ^ 2 * ((n : ℝ) + 1) := by rw [← hy2]; ring
    have e2 : 2 * (n : ℝ) * x * (2 * (n : ℝ) * x) = 4 * (n : ℝ) ^ 2 * n := by rw [← hx2]; ring
    rw [e1, e2] at hsq
    nlinarith

/-- `∑_{j<d} √(j+1) ≥ (2/3) d √d`. -/
theorem sum_sqrt_ge (d : ℕ) :
    (2 / 3 : ℝ) * ((d : ℝ) * Real.sqrt d) ≤ ∑ j ∈ range d, Real.sqrt ((j : ℝ) + 1) := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have := sqrt_step n
    push_cast
    linarith

/-- The local theorem in the form used for summation: `j + 1 ≤ 4 (2g+3)(g+1)` gives
`√(j+1) ≤ √8 (g + 5/4)`. -/
theorem sqrt_le_of_local (j g : ℕ) (h : j + 1 ≤ 4 * (2 * g + 3) * (g + 1)) :
    Real.sqrt ((j : ℝ) + 1) ≤ Real.sqrt 8 * ((g : ℝ) + 5 / 4) := by
  have hg : (0 : ℝ) ≤ (g : ℝ) + 5 / 4 := by positivity
  have h' : ((j : ℝ) + 1) ≤ 8 * ((g : ℝ) + 5 / 4) ^ 2 := by
    have : ((j + 1 : ℕ) : ℝ) ≤ ((4 * (2 * g + 3) * (g + 1) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    nlinarith
  calc Real.sqrt ((j : ℝ) + 1) ≤ Real.sqrt (8 * ((g : ℝ) + 5 / 4) ^ 2) := Real.sqrt_le_sqrt h'
    _ = Real.sqrt 8 * ((g : ℝ) + 5 / 4) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hg]

/-- Summation of the local theorem over `j < d`. -/
theorem sum_increments (d : ℕ) (g : ℕ → ℕ) (h : ∀ j < d, j + 1 ≤ 4 * (2 * g j + 3) * (g j + 1)) :
    2 / (3 * Real.sqrt 8) * ((d : ℝ) * Real.sqrt d) - 5 * (d : ℝ) / 4 ≤
      ∑ j ∈ range d, (g j : ℝ) := by
  have h8 : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hsum : ∑ j ∈ range d, Real.sqrt ((j : ℝ) + 1) ≤
      Real.sqrt 8 * (∑ j ∈ range d, (g j : ℝ) + 5 * (d : ℝ) / 4) := by
    calc ∑ j ∈ range d, Real.sqrt ((j : ℝ) + 1)
        ≤ ∑ j ∈ range d, Real.sqrt 8 * ((g j : ℝ) + 5 / 4) :=
          sum_le_sum fun j hj => sqrt_le_of_local j (g j) (h j (mem_range.mp hj))
      _ = Real.sqrt 8 * (∑ j ∈ range d, (g j : ℝ) + 5 * (d : ℝ) / 4) := by
          rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; ring
  have h2 := (sum_sqrt_ge d).trans hsum
  rw [div_mul_eq_mul_div, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  nlinarith

/-- Telescoping: `∑_{j<d} (D (j+1) - D j) + D 0 = D d` for a monotone sequence of naturals. -/
theorem sum_tsub_add (D : ℕ → ℕ) (hmono : ∀ j, D j ≤ D (j + 1)) (d : ℕ) :
    ∑ j ∈ range d, (D (j + 1) - D j) + D 0 = D d := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have := hmono n
    omega

/-- From the local theorem for every `j < d` and `D d ≤ s` to the finite lower bound. -/
theorem finite_of_increments (d s : ℕ) (D : ℕ → ℕ) (hmono : ∀ j, D j ≤ D (j + 1))
    (hs : D d ≤ s)
    (hloc : ∀ j < d, j + 1 ≤ 4 * (2 * (D (j + 1) - D j) + 3) * (D (j + 1) - D j + 1)) :
    2 / (3 * Real.sqrt 8) * (d : ℝ) ^ ((3 : ℝ) / 2) - 5 * (d : ℝ) / 4 ≤ (s : ℝ) := by
  rw [rpow_threeHalves (Nat.cast_nonneg d)]
  have h1 := sum_increments d (fun j => D (j + 1) - D j) hloc
  have h2 : ∑ j ∈ range d, (D (j + 1) - D j) ≤ s := by
    have := sum_tsub_add D hmono d
    omega
  have h3 : ∑ j ∈ range d, ((D (j + 1) - D j : ℕ) : ℝ) ≤ (s : ℝ) := by
    rw [← Nat.cast_sum]; exact_mod_cast h2
  linarith

/-- The finite bound in the variables `t = √(2d)` and `u = √p`: with `p ≥ 4`,
`p - 2 ≤ 2d ≤ p` and `s ≥ (2/(3√8)) d √d - 5d/4`, one has `24 s ≥ 2u^3 - 15u^2 - 8u`. -/
theorem key_bound (p d s : ℝ) (hp : 4 ≤ p) (hd0 : 0 ≤ d) (hd1 : p - 2 ≤ 2 * d) (hd2 : 2 * d ≤ p)
    (hs : 2 / (3 * Real.sqrt 8) * (d * Real.sqrt d) - 5 * d / 4 ≤ s) :
    2 * Real.sqrt p ^ 3 - 15 * Real.sqrt p ^ 2 - 8 * Real.sqrt p ≤ 24 * s := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  set t := Real.sqrt 2 * Real.sqrt d with ht
  set u := Real.sqrt p with hu
  have hsd : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd0
  have ht0 : 0 ≤ t := by positivity
  have ht2 : t ^ 2 = 2 * d := by rw [ht, mul_pow, sq, sq, h2, hsd]
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = p := Real.sq_sqrt (by linarith)
  have hu2' : 2 ≤ u := by nlinarith
  -- the main term: (2/(3√8)) d √d = t^3/12
  have hmain : 2 / (3 * Real.sqrt 8) * (d * Real.sqrt d) = t ^ 3 / 12 := by
    have e3 : t ^ 3 = 2 * Real.sqrt 2 * (d * Real.sqrt d) := by
      rw [ht, mul_pow]
      have a1 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, sq, h2]
      have a2 : Real.sqrt d ^ 3 = d * Real.sqrt d := by rw [pow_succ, sq, hsd]
      rw [a1, a2]
    rw [e3, h8, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by norm_num)]
    linear_combination (-12 * d * Real.sqrt d) * h2
  rw [hmain] at hs
  -- t ≤ u and u^2 - 2 ≤ t^2
  have htu : t ≤ u := by nlinarith
  have htu2 : u ^ 2 - 2 ≤ t ^ 2 := by linarith
  -- t^3 ≥ u^3 - 4u
  have ht3 : u ^ 3 - 4 * u ≤ t ^ 3 := by
    have a1 : u ^ 2 - 2 ≤ t * u := by nlinarith
    have a2 : 0 ≤ u ^ 2 - 2 := by nlinarith
    have a3 : (u ^ 2 - 2) * (u ^ 2 - 2) ≤ (t * u) * t ^ 2 :=
      mul_le_mul a1 htu2 a2 (by nlinarith)
    have a4 : u * (u ^ 3 - 4 * u) ≤ u * t ^ 3 := by nlinarith
    exact le_of_mul_le_mul_left a4 (by linarith)
  nlinarith

/-- `d = halfDeg p` satisfies `p - 2 ≤ 2d ≤ p` (as reals), for `p ≥ 1`. -/
theorem halfDeg_bounds (p : ℕ) (hp : 1 ≤ p) :
    (p : ℝ) - 2 ≤ 2 * (halfDeg p : ℝ) ∧ 2 * (halfDeg p : ℝ) ≤ p := by
  have h1 : p ≤ 2 * halfDeg p + 2 := by unfold halfDeg; omega
  have h2 : 2 * halfDeg p ≤ p := by unfold halfDeg; omega
  constructor
  · have : (p : ℝ) ≤ ((2 * halfDeg p + 2 : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at this; linarith
  · exact_mod_cast h2

/-- The finite form, in the variable `u = √p`, for `p ≥ 4`. -/
theorem finite_u (hF : GrowthLowerFiniteClaim) (p s : ℕ) (hp : 4 ≤ p) (hs : s ∈ OrderStages p) :
    2 * Real.sqrt p ^ 3 - 15 * Real.sqrt p ^ 2 - 8 * Real.sqrt p ≤ 24 * (s : ℝ) := by
  have h := hF p s hs
  rw [rpow_threeHalves (Nat.cast_nonneg _)] at h
  obtain ⟨b1, b2⟩ := halfDeg_bounds p (by omega)
  exact key_bound p (halfDeg p) s (by exact_mod_cast hp) (Nat.cast_nonneg _) b1 b2 h

/-- The integer form follows from the finite form. -/
theorem lowerInt_of_finite (hF : GrowthLowerFiniteClaim) : GrowthLowerIntClaim := by
  intro p s hp hs
  have h := finite_u hF p s (by omega) hs
  set u := Real.sqrt p with hu
  have hu2 : u ^ 2 = p := Real.sq_sqrt (Nat.cast_nonneg _)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hp' : (256 : ℝ) ≤ p := by exact_mod_cast hp
  have hu16 : 16 ≤ u := by nlinarith
  have hcube : u ^ 3 ≤ 24 * (s : ℝ) := by nlinarith
  have hu3 : 0 ≤ u ^ 3 := by positivity
  have hsq : (u ^ 3) ^ 2 ≤ (24 * (s : ℝ)) ^ 2 := pow_le_pow_left₀ hu3 hcube 2
  have e : (u ^ 3) ^ 2 = (p : ℝ) ^ 3 := by rw [← hu2]; ring
  rw [e] at hsq
  have : ((p ^ 3 : ℕ) : ℝ) ≤ ((576 * s ^ 2 : ℕ) : ℝ) := by push_cast; nlinarith
  exact_mod_cast this

/-- The `ε` form of `liminf a(p)/p^{3/2} ≥ 1/12` follows from the finite form. -/
theorem lower_of_finite (hF : GrowthLowerFiniteClaim) : GrowthLowerClaim := by
  intro ε hε
  refine ⟨⌈1 / ε ^ 2⌉₊ + 4, fun p s hp hs => ?_⟩
  have h := finite_u hF p s (by omega) hs
  rw [rpow_threeHalves (Nat.cast_nonneg _)]
  set u := Real.sqrt p with hu
  have hu2 : u ^ 2 = p := Real.sq_sqrt (Nat.cast_nonneg _)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hp4 : (4 : ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p by omega)
  have hu1 : 1 ≤ u := by nlinarith
  have hpe : 1 / ε ^ 2 ≤ (p : ℝ) := by
    have := Nat.le_ceil (1 / ε ^ 2)
    have h' : ((⌈1 / ε ^ 2⌉₊ : ℕ) : ℝ) ≤ p := by exact_mod_cast (show ⌈1 / ε ^ 2⌉₊ ≤ p by omega)
    linarith
  have heu : 1 ≤ ε * u := by
    have h1 : 1 ≤ ε ^ 2 * (p : ℝ) := by
      rw [div_le_iff₀ (by positivity)] at hpe; linarith
    have h2 : (ε * u) ^ 2 = ε ^ 2 * p := by rw [mul_pow, hu2]
    nlinarith [sq_nonneg (ε * u - 1), mul_pos hε (lt_of_lt_of_le one_pos hu1)]
  have e : (p : ℝ) * u = u ^ 3 := by rw [← hu2]; ring
  rw [e]
  have h3 : 24 * u ^ 2 ≤ 24 * ε * u ^ 3 := by nlinarith
  nlinarith

end RK9Growth.Arith

#print axioms RK9Growth.Arith.sqrt_step
#print axioms RK9Growth.Arith.sum_sqrt_ge
#print axioms RK9Growth.Arith.sqrt_le_of_local
#print axioms RK9Growth.Arith.sum_increments
#print axioms RK9Growth.Arith.sum_tsub_add
#print axioms RK9Growth.Arith.finite_of_increments
#print axioms RK9Growth.Arith.key_bound
#print axioms RK9Growth.Arith.halfDeg_bounds
#print axioms RK9Growth.Arith.finite_u
#print axioms RK9Growth.Arith.lowerInt_of_finite
#print axioms RK9Growth.Arith.lower_of_finite
