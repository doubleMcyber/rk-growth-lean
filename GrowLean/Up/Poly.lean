import Mathlib

/-!
# Polynomial toolkit for the upper bound (glup)

* `J`: the antiderivative with zero constant term, over a field of characteristic zero, with
  `derivative (J p) = p`, `(J p).coeff 0 = 0`, uniqueness `eq_J`, linearity, and commutation with
  ring maps between such fields.
* Iterates: `derivative^[k] (J^[k] p) = p`, `X^k ∣ J^[k] p`, and `J^[k] (derivative^[k] p) = p`
  when `X^k ∣ p`.
* `Mom a k f`: `∫_0^a q f = 0` for every `q` of degree `< k`, written `(J (q * f)).eval a = 0`.
  The moment lemmas `mom_of_dvd`, `mom_mul_of_deriv`, `mom_mul_low` replace the kernel argument
  of AnchorForcing in QUAD_SHARP_PROOF.md section 2.
* `nodeL K r = ∏_{a<r} (X - a)` and the Lagrange basis on the nodes `0, ..., m-1`.
-/

namespace RK9Growth.Up

open Polynomial

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

section J

variable {K : Type*} [Field K] [CharZero K]

/-- Antiderivative with zero constant term. -/
noncomputable def J (p : K[X]) : K[X] :=
  ∑ n ∈ Finset.range (p.natDegree + 1), C (p.coeff n / (n + 1)) * X ^ (n + 1)

theorem coeff_J_zero (p : K[X]) : (J p).coeff 0 = 0 := by
  simp [J, finset_sum_coeff, coeff_C_mul_X_pow]

theorem coeff_J_succ (p : K[X]) (m : ℕ) : (J p).coeff (m + 1) = p.coeff m / (m + 1) := by
  simp only [J, finset_sum_coeff, coeff_C_mul_X_pow]
  by_cases hm : m < p.natDegree + 1
  · rw [Finset.sum_eq_single m]
    · simp
    · intro n _ hn
      rw [if_neg (by omega)]
    · intro h
      exact absurd (Finset.mem_range.mpr hm) h
  · rw [Finset.sum_eq_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_div]
    · intro n hn
      have : n < p.natDegree + 1 := Finset.mem_range.mp hn
      rw [if_neg (by omega)]

theorem eval_zero_J (p : K[X]) : (J p).eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_J_zero]

theorem derivative_J (p : K[X]) : derivative (J p) = p := by
  ext m
  rw [coeff_derivative, coeff_J_succ]
  have : (m : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  exact div_mul_cancel₀ _ this

/-- Uniqueness of the antiderivative with zero constant term. -/
theorem eq_J {q p : K[X]} (h1 : derivative q = p) (h0 : q.coeff 0 = 0) : q = J p := by
  ext m
  cases m with
  | zero => rw [coeff_J_zero, h0]
  | succ m =>
    rw [coeff_J_succ, ← h1, coeff_derivative]
    have : (m : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    rw [mul_div_cancel_right₀ _ this]

theorem eq_J' {q p : K[X]} (h1 : derivative q = p) (h0 : q.eval 0 = 0) : q = J p :=
  eq_J h1 (by rw [coeff_zero_eq_eval_zero, h0])

theorem J_derivative (q : K[X]) : J (derivative q) = q - C (q.eval 0) :=
  (eq_J' (by simp) (by simp)).symm

theorem J_derivative_of_eval_zero {q : K[X]} (h : q.eval 0 = 0) : J (derivative q) = q := by
  rw [J_derivative, h, C_0, sub_zero]

theorem J_add (p q : K[X]) : J (p + q) = J p + J q :=
  (eq_J (by simp [derivative_J]) (by simp [coeff_J_zero])).symm

theorem J_C_mul (c : K) (p : K[X]) : J (C c * p) = C c * J p :=
  (eq_J (by simp [derivative_J]) (by simp [coeff_J_zero])).symm

theorem J_zero : J (0 : K[X]) = 0 :=
  (eq_J (by simp) (by simp)).symm

theorem J_neg (p : K[X]) : J (-p) = -J p :=
  (eq_J (by simp [derivative_J]) (by simp [coeff_J_zero])).symm

theorem J_sub (p q : K[X]) : J (p - q) = J p - J q :=
  (eq_J (by simp [derivative_J]) (by simp [coeff_J_zero])).symm

/-- `J` as a linear map. -/
noncomputable def Jl : K[X] →ₗ[K] K[X] where
  toFun := J
  map_add' := J_add
  map_smul' c p := by
    simp only [RingHom.id_apply, smul_eq_C_mul]
    exact J_C_mul c p

theorem Jl_apply (p : K[X]) : Jl p = J p := rfl

theorem natDegree_J_le (p : K[X]) : (J p).natDegree ≤ p.natDegree + 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  rw [coeff_J_succ, coeff_eq_zero_of_natDegree_lt (by omega), zero_div]

theorem natDegree_J_le_of {p : K[X]} {e : ℕ} (h : p.natDegree ≤ e) : (J p).natDegree ≤ e + 1 :=
  (natDegree_J_le p).trans (by omega)

theorem map_J {L : Type*} [Field L] [CharZero L] (f : K →+* L) (p : K[X]) :
    (J p).map f = J (p.map f) :=
  eq_J (by rw [derivative_map, derivative_J]) (by rw [coeff_map, coeff_J_zero, map_zero])

/-! ### Iterates -/

theorem iterate_derivative_iterate_J (k : ℕ) (p : K[X]) : derivative^[k] (J^[k] p) = p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', derivative_J, ih]

theorem X_pow_succ_dvd_J {k : ℕ} {q : K[X]} (h : X ^ k ∣ q) : X ^ (k + 1) ∣ J q := by
  rw [X_pow_dvd_iff] at h ⊢
  intro d hd
  cases d with
  | zero => exact coeff_J_zero q
  | succ d => rw [coeff_J_succ, h d (by omega), zero_div]

theorem X_pow_dvd_iterate_J (k : ℕ) (p : K[X]) : X ^ k ∣ J^[k] p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact X_pow_succ_dvd_J ih

theorem X_pow_dvd_derivative {k : ℕ} {p : K[X]} (h : X ^ (k + 1) ∣ p) : X ^ k ∣ derivative p := by
  rw [X_pow_dvd_iff] at h ⊢
  intro d hd
  rw [coeff_derivative, h (d + 1) (by omega), zero_mul]

theorem iterate_J_iterate_derivative : ∀ (k : ℕ) (p : K[X]), X ^ k ∣ p →
    J^[k] (derivative^[k] p) = p
  | 0, p, _ => rfl
  | k + 1, p, h => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
      iterate_J_iterate_derivative k (derivative p) (X_pow_dvd_derivative h)]
    apply J_derivative_of_eval_zero
    rw [← coeff_zero_eq_eval_zero]
    exact (X_pow_dvd_iff.mp h) 0 (by omega)

theorem natDegree_iterate_J_le (k : ℕ) (p : K[X]) : (J^[k] p).natDegree ≤ p.natDegree + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (natDegree_J_le _).trans (by omega)

theorem iterate_J_add (k : ℕ) (p q : K[X]) : J^[k] (p + q) = J^[k] p + J^[k] q := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, J_add]

theorem iterate_J_sub (k : ℕ) (p q : K[X]) : J^[k] (p - q) = J^[k] p - J^[k] q := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, J_sub]

theorem iterate_J_zero (k : ℕ) : J^[k] (0 : K[X]) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, J_zero]

theorem map_iterate_J {L : Type*} [Field L] [CharZero L] (f : K →+* L) (k : ℕ) (p : K[X]) :
    (J^[k] p).map f = J^[k] (p.map f) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_J, ih]

theorem map_iterate_derivative {L : Type*} [Field L] (f : K →+* L) (k : ℕ) (p : K[X]) :
    (derivative^[k] p).map f = derivative^[k] (p.map f) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← derivative_map, ih]

/-! ### Divisibility by powers of `X - a` -/

theorem dvd_derivative_of_pow_succ_dvd {a : K} {k : ℕ} {g : K[X]} (h : (X - C a) ^ (k + 1) ∣ g) :
    (X - C a) ^ k ∣ derivative g := by
  obtain ⟨u, rfl⟩ := h
  rw [derivative_mul, derivative_X_sub_C_pow]
  apply dvd_add
  · rw [Nat.add_sub_cancel]
    exact Dvd.dvd.mul_right (Dvd.intro_left _ rfl) _
  · exact Dvd.dvd.mul_right (pow_dvd_pow _ (Nat.le_succ k)) _

theorem dvd_iterate_derivative {a : K} (m : ℕ) : ∀ (j : ℕ) (g : K[X]), (X - C a) ^ (m + j) ∣ g →
    (X - C a) ^ m ∣ derivative^[j] g
  | 0, _, h => h
  | j + 1, g, h => by
    rw [Function.iterate_succ_apply]
    apply dvd_iterate_derivative m j (derivative g)
    apply dvd_derivative_of_pow_succ_dvd
    rwa [show m + j + 1 = m + (j + 1) by ring]

/-! ### Moments -/

/-- `Mom a k f`: the integral of `q * f` from `0` to `a` vanishes for every `q` of degree `< k`. -/
def Mom (a : K) (k : ℕ) (f : K[X]) : Prop :=
  ∀ q : K[X], q.natDegree < k → (J (q * f)).eval a = 0

theorem mom_zero_right (a : K) (k : ℕ) : Mom a k (0 : K[X]) := fun q _ => by
  rw [mul_zero, J_zero, eval_zero]

theorem mom_add {a : K} {k : ℕ} {f g : K[X]} (hf : Mom a k f) (hg : Mom a k g) :
    Mom a k (f + g) := fun q hq => by
  rw [mul_add, J_add, eval_add, hf q hq, hg q hq, add_zero]

theorem mom_anti {a : K} {k k' : ℕ} {f : K[X]} (hk : k' ≤ k) (h : Mom a k f) : Mom a k' f :=
  fun q hq => h q (by omega)

/-- Integration by parts, form 1. -/
theorem J_mul_ibp (q f : K[X]) : J (q * f) = q * J f - J (derivative q * J f) :=
  (eq_J (by rw [derivative_sub, derivative_mul, derivative_J, derivative_J]; ring)
    (by rw [coeff_sub, mul_coeff_zero, coeff_J_zero, coeff_J_zero, mul_zero, sub_zero])).symm

/-- Integration by parts, form 2. -/
theorem J_mul_ibp' (Q f : K[X]) : J (Q * f) = J Q * f - J (J Q * derivative f) :=
  (eq_J (by rw [derivative_sub, derivative_mul, derivative_J, derivative_J]; ring)
    (by rw [coeff_sub, mul_coeff_zero, coeff_J_zero, coeff_J_zero, zero_mul, sub_zero])).symm

theorem eval_J_of_dvd {a : K} {g : K[X]} (h : X - C a ∣ g) : g.eval a = 0 :=
  (dvd_iff_isRoot.mp h).eq_zero

/-- Moment lemma (i): a zero of order `k` of `J^[k] f` at `a` gives `k` vanishing moments. -/
theorem mom_of_dvd {a : K} : ∀ (k : ℕ) (f : K[X]), (X - C a) ^ k ∣ J^[k] f → Mom a k f
  | 0, _, _ => fun _ hq => absurd hq (Nat.not_lt_zero _)
  | k + 1, f, h => by
    have hg : (X - C a) ^ (k + 1) ∣ J^[k] (J f) := by rwa [← Function.iterate_succ_apply]
    have IH := mom_of_dvd k (J f) (dvd_trans (pow_dvd_pow _ (Nat.le_succ k)) hg)
    have hga : (J f).eval a = 0 := by
      have h1 := dvd_iterate_derivative 1 k (J^[k] (J f)) (by rwa [Nat.add_comm])
      rw [iterate_derivative_iterate_J, pow_one] at h1
      exact eval_J_of_dvd h1
    intro q hq
    rw [J_mul_ibp, eval_sub, eval_mul, hga, mul_zero, zero_sub, neg_eq_zero]
    by_cases hq0 : q.natDegree = 0
    · rw [derivative_of_natDegree_zero hq0, zero_mul, J_zero, eval_zero]
    · exact IH _ (by have := natDegree_derivative_lt hq0; omega)

/-- Moment lemma (ii): multiplying by a polynomial of degree `≤ e` costs `e + 1` moments of the
derivative, for a polynomial vanishing at `0`. -/
theorem mom_mul_of_deriv {a : K} {k e : ℕ} {f m : K[X]} (hf0 : f.eval 0 = 0)
    (hf : Mom a (k + e + 1) (derivative f)) (hm : m.natDegree ≤ e) : Mom a k (m * f) := by
  intro q hq
  have hfa : f.eval a = 0 := by
    have h1 := hf 1 (by rw [natDegree_one]; omega)
    rwa [one_mul, J_derivative_of_eval_zero hf0] at h1
  rw [← mul_assoc, J_mul_ibp', eval_sub, eval_mul, hfa, mul_zero, zero_sub, neg_eq_zero]
  apply hf
  have h2 := natDegree_J_le (q * m)
  have h3 := natDegree_mul_le (p := q) (q := m)
  omega

/-- Moment lemma (iii): multiplying by a polynomial of degree `≤ e` costs `e` moments. -/
theorem mom_mul_low {a : K} {k e : ℕ} {f m : K[X]} (hf : Mom a (k + e) f) (hm : m.natDegree ≤ e) :
    Mom a k (m * f) := by
  intro q hq
  rw [← mul_assoc]
  apply hf
  have h3 := natDegree_mul_le (p := q) (q := m)
  omega

end J

/-! ## Nodes and the Lagrange basis on `0, ..., m - 1` -/

section Nodes

variable {K : Type*} [Field K] [CharZero K]

/-- `nodeL K r = ∏_{a < r} (X - a)`. -/
noncomputable def nodeL (K : Type*) [Field K] (r : ℕ) : K[X] :=
  ∏ a ∈ Finset.range r, (X - C (a : K))

theorem nodeL_monic (r : ℕ) : (nodeL K r).Monic :=
  monic_prod_of_monic _ _ fun a _ => monic_X_sub_C _

theorem natDegree_nodeL (r : ℕ) : (nodeL K r).natDegree = r := by
  rw [nodeL, natDegree_prod_of_monic _ _ fun a _ => monic_X_sub_C _]
  simp only [natDegree_X_sub_C]
  simp

theorem X_sub_C_dvd_nodeL {r a : ℕ} (ha : a < r) : X - C (a : K) ∣ nodeL K r :=
  Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr ha)

theorem eval_nodeL {r a : ℕ} (ha : a < r) : (nodeL K r).eval (a : K) = 0 :=
  eval_J_of_dvd (X_sub_C_dvd_nodeL ha)

theorem X_dvd_nodeL {r : ℕ} (hr : 1 ≤ r) : X ∣ nodeL K r := by
  have := X_sub_C_dvd_nodeL (K := K) (a := 0) (r := r) (by omega)
  simpa using this

theorem eval_derivative_nodeL_ne {r a : ℕ} (ha : a < r) :
    (derivative (nodeL K r)).eval (a : K) ≠ 0 := by
  have hmem : a ∈ Finset.range r := Finset.mem_range.mpr ha
  have hsplit : nodeL K r = (X - C (a : K)) * ∏ b ∈ (Finset.range r).erase a, (X - C (b : K)) :=
    (Finset.mul_prod_erase _ _ hmem).symm
  rw [hsplit, derivative_mul, eval_add, eval_mul, eval_mul, eval_sub, eval_X, eval_C, sub_self,
    zero_mul, add_zero, derivative_sub, derivative_X, derivative_C, sub_zero, eval_one, one_mul,
    eval_prod]
  rw [Finset.prod_ne_zero_iff]
  intro b hb
  rw [eval_sub, eval_X, eval_C, sub_ne_zero]
  exact_mod_cast (Finset.ne_of_mem_erase hb).symm

theorem map_nodeL {L : Type*} [Field L] [CharZero L] (f : K →+* L) (r : ℕ) :
    (nodeL K r).map f = nodeL L r := by
  simp [nodeL, Polynomial.map_prod]

/-- The Lagrange basis polynomial for node `i` among `0, ..., m - 1`. -/
noncomputable def lbasis (K : Type*) [Field K] (m i : ℕ) : K[X] :=
  Lagrange.basis (Finset.range m) (fun j : ℕ => (j : K)) i

theorem injOn_natCast (m : ℕ) : Set.InjOn (fun j : ℕ => (j : K)) (Finset.range m : Set ℕ) :=
  fun _ _ _ _ h => Nat.cast_injective (R := K) h

theorem eval_lbasis {m i j : ℕ} (hi : i < m) (hj : j < m) :
    (lbasis K m i).eval (j : K) = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    exact Lagrange.eval_basis_self (injOn_natCast m) (Finset.mem_range.mpr hi)
  · exact Lagrange.eval_basis_of_ne h (Finset.mem_range.mpr hj)

theorem natDegree_lbasis {m i : ℕ} (hi : i < m) : (lbasis K m i).natDegree = m - 1 := by
  rw [lbasis, Lagrange.natDegree_basis (injOn_natCast m) (Finset.mem_range.mpr hi),
    Finset.card_range]

/-- Two polynomials of degree `< m` that agree at `0, ..., m - 1` are equal. -/
theorem eq_of_eval_nodes {m : ℕ} {p q : K[X]} (hp : p.natDegree < m) (hq : q.natDegree < m)
    (h : ∀ j < m, p.eval (j : K) = q.eval (j : K)) : p = q := by
  classical
  apply Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq ((Finset.range m).image (fun j : ℕ => (j : K)))
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    calc (p - q).degree ≤ max p.degree q.degree := degree_sub_le p q
      _ < m := by
        rw [max_lt_iff]
        exact ⟨(degree_le_natDegree).trans_lt (by exact_mod_cast hp),
          (degree_le_natDegree).trans_lt (by exact_mod_cast hq)⟩
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact h j (Finset.mem_range.mp hj)

end Nodes

end RK9Growth.Up
