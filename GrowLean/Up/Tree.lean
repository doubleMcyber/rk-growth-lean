import GrowLean.Up.Poly
import GrowLean.Statement

/-!
# B-series on plane rooted trees (glup)

The written proof (QUAD_SHARP_PROOF.md) works with Taylor jets in the step size `h`. Here every
quantity is a function on `RK9.RTree`; "modulo `h^m`" is agreement on every tree with fewer than
`m` vertices (`Agree m`).

* `hf a (node ts) = ∏ a(child)`: one field call `h f(y)` applied to the B-series `a`.
* `lin a v (node ts)`: the product rule over the children, `h f'(y) v`.
* `ex t = t^{|t|} / γ(t)` in `ℝ[X]`: the exact flow, `hf ex = derivative ∘ ex` (`hf_ex`).
* `ghost Y F`: the solution of `P' = F + lin Y P`, `P(0) = 0`, defined by recursion on trees.
-/

namespace RK9Growth.Up

open RK9 RK9.RTree Polynomial

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-! ## Trees -/

/-- The children of the root. -/
def kids : RTree → List RTree
  | node ts => ts

@[simp] theorem kids_node (ts : List RTree) : kids (node ts) = ts := rfl

theorem order_node' (ts : List RTree) : (node ts).order = orderList ts + 1 := by
  rw [RTree.order]

theorem orderList_nil' : orderList [] = 0 := by rw [RTree.orderList]

theorem orderList_cons' (u : RTree) (us : List RTree) :
    orderList (u :: us) = u.order + orderList us := by
  rw [RTree.orderList]

theorem order_pos (t : RTree) : 0 < t.order := by
  cases t with
  | node ts => rw [order_node']; exact Nat.succ_pos _

theorem le_orderList_of_mem {u : RTree} : ∀ {ts : List RTree}, u ∈ ts → u.order ≤ orderList ts
  | [], h => by simp at h
  | v :: vs, h => by
    rw [orderList_cons']
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := le_orderList_of_mem h; omega

theorem order_lt_of_mem {u : RTree} {ts : List RTree} (h : u ∈ ts) :
    u.order < (node ts).order := by
  have := le_orderList_of_mem h
  rw [order_node']; omega

/-- Induction on trees through the list of children. -/
theorem tree_ind {P : RTree → Prop} (h : ∀ ts, (∀ u ∈ ts, P u) → P (node ts)) : ∀ t, P t := by
  suffices H : ∀ n, ∀ t : RTree, t.order < n → P t from fun t => H _ t (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro t ht; omega
  | succ n ih =>
    intro t ht
    cases t with
    | node ts =>
      apply h
      intro u hu
      apply ih
      have := order_lt_of_mem hu
      omega

theorem eq_leaf_of_order_le_one {t : RTree} (h : t.order ≤ 1) : t = node [] := by
  cases t with
  | node ts =>
    cases ts with
    | nil => rfl
    | cons u us =>
      rw [order_node', orderList_cons'] at h
      have := order_pos u
      omega

theorem order_leaf : (node []).order = 1 := by rw [order_node', orderList_nil']

mutual
theorem density_pos'' : ∀ t : RTree, 0 < t.density
  | .node ts => by
    rw [RTree.density]
    exact Nat.mul_pos (Nat.succ_pos _) (densityList_pos'' ts)
theorem densityList_pos'' : ∀ ts : List RTree, 0 < RTree.densityList ts
  | [] => by rw [RTree.densityList]; exact Nat.one_pos
  | t :: ts => by
    rw [RTree.densityList]
    exact Nat.mul_pos (density_pos'' t) (densityList_pos'' ts)
end

/-! ## Field calls and their linearization -/

section Ops

variable {R : Type*} [CommRing R]

/-- One field call: `hf a (node ts) = ∏_{u ∈ ts} a u`. -/
def hf (a : RTree → R) (t : RTree) : R := ((kids t).map a).prod

/-- The product rule over a list of children. -/
def linL (a v : RTree → R) : List RTree → R
  | [] => 0
  | u :: us => v u * (us.map a).prod + a u * linL a v us

/-- The linearization of `hf` at `a` in the direction `v`. -/
def lin (a v : RTree → R) (t : RTree) : R := linL a v (kids t)

/-- Agreement on every tree with fewer than `m` vertices ("equal modulo `h^m`"). -/
def Agree (m : ℕ) (V W : RTree → R) : Prop := ∀ t : RTree, t.order < m → V t = W t

theorem hf_node (a : RTree → R) (ts : List RTree) : hf a (node ts) = (ts.map a).prod := rfl

theorem lin_node (a v : RTree → R) (ts : List RTree) : lin a v (node ts) = linL a v ts := rfl

theorem linL_nil (a v : RTree → R) : linL a v [] = 0 := rfl

theorem linL_cons (a v : RTree → R) (u : RTree) (us : List RTree) :
    linL a v (u :: us) = v u * (us.map a).prod + a u * linL a v us := rfl

theorem Agree.mono {m m' : ℕ} {V W : RTree → R} (h : Agree m V W) (hm : m' ≤ m) : Agree m' V W :=
  fun t ht => h t (by omega)

theorem Agree.trans {m : ℕ} {U V W : RTree → R} (h1 : Agree m U V) (h2 : Agree m V W) :
    Agree m U W := fun t ht => (h1 t ht).trans (h2 t ht)

theorem Agree.symm {m : ℕ} {V W : RTree → R} (h : Agree m V W) : Agree m W V :=
  fun t ht => (h t ht).symm

theorem Agree.refl (m : ℕ) (V : RTree → R) : Agree m V V := fun _ _ => rfl

theorem linL_eq_zero (a v : RTree → R) :
    ∀ {us : List RTree}, (∀ u ∈ us, v u = 0) → linL a v us = 0
  | [], _ => rfl
  | u :: us, h => by
    rw [linL_cons, h u (List.mem_cons_self ..),
      linL_eq_zero a v (fun w hw => h w (List.mem_cons_of_mem _ hw))]
    ring

theorem linL_congr {a b v w : RTree → R} :
    ∀ {us : List RTree}, (∀ u ∈ us, a u = b u) → (∀ u ∈ us, v u = w u) →
      linL a v us = linL b w us
  | [], _, _ => rfl
  | u :: us, ha, hv => by
    rw [linL_cons, linL_cons, ha u (List.mem_cons_self ..), hv u (List.mem_cons_self ..),
      linL_congr (fun x hx => ha x (List.mem_cons_of_mem _ hx))
        (fun x hx => hv x (List.mem_cons_of_mem _ hx)),
      List.map_congr_left (fun x hx => ha x (List.mem_cons_of_mem _ hx))]

theorem linL_add (a v w : RTree → R) :
    ∀ us : List RTree, linL a (fun u => v u + w u) us = linL a v us + linL a w us
  | [] => by simp [linL_nil]
  | u :: us => by
    rw [linL_cons, linL_cons, linL_cons, linL_add a v w us]
    ring

theorem linL_sub (a v w : RTree → R) :
    ∀ us : List RTree, linL a (fun u => v u - w u) us = linL a v us - linL a w us
  | [] => by simp [linL_nil]
  | u :: us => by
    rw [linL_cons, linL_cons, linL_cons, linL_sub a v w us]
    ring

theorem linL_mul (a v : RTree → R) (c : R) :
    ∀ us : List RTree, linL a (fun u => c * v u) us = c * linL a v us
  | [] => by simp [linL_nil]
  | u :: us => by
    rw [linL_cons, linL_cons, linL_mul a v c us]
    ring

theorem linL_sum (a : RTree → R) (v : ℕ → RTree → R) (s : Finset ℕ) (us : List RTree) :
    linL a (fun u => ∑ i ∈ s, v i u) us = ∑ i ∈ s, linL a (v i) us := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact linL_eq_zero a _ (fun _ _ => rfl)
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [linL_add a (v j) (fun u => ∑ i ∈ s, v i u), ih]

theorem lin_add (a v w : RTree → R) (t : RTree) :
    lin a (fun u => v u + w u) t = lin a v t + lin a w t := linL_add a v w _

theorem lin_sub (a v w : RTree → R) (t : RTree) :
    lin a (fun u => v u - w u) t = lin a v t - lin a w t := linL_sub a v w _

theorem lin_mul (a v : RTree → R) (c : R) (t : RTree) :
    lin a (fun u => c * v u) t = c * lin a v t := linL_mul a v c _

theorem lin_sum (a : RTree → R) (v : ℕ → RTree → R) (s : Finset ℕ) (t : RTree) :
    lin a (fun u => ∑ i ∈ s, v i u) t = ∑ i ∈ s, lin a (v i) t := linL_sum a v s _

/-- `lin` only sees the children. -/
theorem lin_congr {m : ℕ} {a b v w : RTree → R} (ha : Agree m a b) (hv : Agree m v w) :
    Agree (m + 1) (lin a v) (lin b w) := by
  intro t ht
  cases t with
  | node ts =>
    exact linL_congr (fun u hu => ha u (by have := order_lt_of_mem (ts := ts) hu; omega))
      (fun u hu => hv u (by have := order_lt_of_mem (ts := ts) hu; omega))

theorem lin_congr_at {a v w : RTree → R} {t : RTree}
    (hv : ∀ u, u.order < t.order → v u = w u) : lin a v t = lin a w t := by
  cases t with
  | node ts =>
    exact linL_congr (fun _ _ => rfl) (fun u hu => hv u (order_lt_of_mem hu))

theorem lin_agree_zero {d : ℕ} {a v : RTree → R} (hv : Agree d v 0) :
    Agree (d + 1) (lin a v) 0 := by
  intro t ht
  cases t with
  | node ts =>
    exact linL_eq_zero a v (fun u hu => hv u (by have := order_lt_of_mem (ts := ts) hu; omega))

theorem hf_congr {m : ℕ} {a b : RTree → R} (h : Agree m a b) : Agree (m + 1) (hf a) (hf b) := by
  intro t ht
  cases t with
  | node ts =>
    rw [hf_node, hf_node, List.map_congr_left
      (fun u hu => h u (by have := order_lt_of_mem (ts := ts) hu; omega))]

/-- The list form of the first-order expansion: at most one child can carry `v`. -/
theorem prod_add_linL {d : ℕ} (a v : RTree → R) (hv : Agree d v 0) :
    ∀ us : List RTree, orderList us < 2 * d →
      (us.map (fun u => a u + v u)).prod = (us.map a).prod + linL a v us
  | [], _ => by simp [linL_nil]
  | u :: us, h => by
    rw [orderList_cons'] at h
    simp only [List.map_cons, List.prod_cons]
    rw [linL_cons, prod_add_linL a v hv us (by omega)]
    have key : v u * linL a v us = 0 := by
      by_cases hu : u.order < d
      · rw [hv u hu, Pi.zero_apply, zero_mul]
      · rw [linL_eq_zero a v (fun w hw => hv w (by have := le_orderList_of_mem hw; omega)),
          mul_zero]
    linear_combination key

/-- `hf (a + v) = hf a + lin a v` modulo `h^{2d+1}` when `v = O(h^d)`. -/
theorem hf_add_agree {d : ℕ} (a v : RTree → R) (hv : Agree d v 0) :
    Agree (2 * d + 1) (hf (fun u => a u + v u)) (fun t => hf a t + lin a v t) := by
  intro t ht
  cases t with
  | node ts =>
    rw [order_node'] at ht
    exact prod_add_linL a v hv ts (by omega)

theorem map_hf {S : Type*} [CommRing S] (f : R →+* S) (a : RTree → R) (t : RTree) :
    f (hf a t) = hf (fun u => f (a u)) t := by
  simp [hf, map_list_prod, List.map_map, Function.comp_def]

theorem map_linL {S : Type*} [CommRing S] (f : R →+* S) (a v : RTree → R) :
    ∀ us : List RTree, f (linL a v us) = linL (fun u => f (a u)) (fun u => f (v u)) us
  | [] => by simp [linL_nil]
  | u :: us => by
    rw [linL_cons, linL_cons, map_add, map_mul, map_mul, map_list_prod, List.map_map,
      map_linL f a v us]
    rfl

theorem map_lin {S : Type*} [CommRing S] (f : R →+* S) (a v : RTree → R) (t : RTree) :
    f (lin a v t) = lin (fun u => f (a u)) (fun u => f (v u)) t := map_linL f a v _

end Ops

/-! ## The exact flow -/

/-- The exact solution as a B-series in the time `X`: `ex t = X^{|t|} / γ(t)`. -/
noncomputable def ex (t : RTree) : ℝ[X] := C (1 / (t.density : ℝ)) * X ^ t.order

theorem prod_map_ex : ∀ ts : List RTree,
    (ts.map ex).prod = C (1 / (densityList ts : ℝ)) * X ^ orderList ts
  | [] => by simp [RTree.densityList, RTree.orderList]
  | u :: us => by
    rw [List.map_cons, List.prod_cons, prod_map_ex us,
      show ex u = C (1 / (u.density : ℝ)) * X ^ u.order from rfl, RTree.densityList, RTree.orderList,
      Nat.cast_mul, ← one_div_mul_one_div, C_mul, pow_add]
    ring

theorem hf_ex (t : RTree) : hf ex t = derivative (ex t) := by
  cases t with
  | node ts =>
    have hd : (0 : ℝ) < densityList ts := by exact_mod_cast densityList_pos'' ts
    have h1 : (0 : ℝ) < (orderList ts : ℝ) + 1 := by positivity
    rw [hf_node, prod_map_ex, ex, order_node', RTree.density, derivative_C_mul_X_pow,
      Nat.add_sub_cancel]
    congr 2
    push_cast
    field_simp

theorem eval_zero_ex (t : RTree) : (ex t).eval 0 = 0 := by
  have := order_pos t
  simp [ex, zero_pow (Nat.pos_iff_ne_zero.mp this)]

theorem eval_one_ex (t : RTree) : (ex t).eval 1 = 1 / (t.density : ℝ) := by
  simp [ex]

theorem natDegree_ex_le (t : RTree) : (ex t).natDegree ≤ t.order := by
  unfold ex
  exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)

/-! ## Degrees -/

theorem natDegree_prod_le_orderList {Y : RTree → ℝ[X]} :
    ∀ {us : List RTree}, (∀ u ∈ us, (Y u).natDegree ≤ u.order) →
      ((us.map Y).prod).natDegree ≤ orderList us
  | [], _ => by simp [RTree.orderList]
  | u :: us, h => by
    rw [List.map_cons, List.prod_cons, orderList_cons']
    exact natDegree_mul_le.trans (add_le_add (h u (List.mem_cons_self ..))
      (natDegree_prod_le_orderList (fun w hw => h w (List.mem_cons_of_mem _ hw))))

theorem natDegree_hf_le {Y : RTree → ℝ[X]} (hY : ∀ u, (Y u).natDegree ≤ u.order) (t : RTree) :
    (hf Y t).natDegree ≤ t.order - 1 := by
  cases t with
  | node ts =>
    rw [hf_node, order_node', Nat.add_sub_cancel]
    exact natDegree_prod_le_orderList (fun u _ => hY u)

/-- Degree of the linearization (the time-degree hypothesis of section 1). -/
theorem natDegree_linL_le {Y V : RTree → ℝ[X]} {d E : ℕ} (hV : Agree d V 0) :
    ∀ {us : List RTree}, (∀ u ∈ us, (Y u).natDegree ≤ u.order) →
      (∀ u ∈ us, (V u).natDegree ≤ E + (u.order - d)) →
      (linL Y V us).natDegree ≤ E + (orderList us - d)
  | [], _, _ => by simp [linL_nil]
  | u :: us, hY, hVd => by
    rw [linL_cons, orderList_cons']
    have hP := natDegree_prod_le_orderList (Y := Y) (us := us)
      (fun w hw => hY w (List.mem_cons_of_mem _ hw))
    have hL := natDegree_linL_le (us := us) hV (fun w hw => hY w (List.mem_cons_of_mem _ hw))
      (fun w hw => hVd w (List.mem_cons_of_mem _ hw))
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · by_cases hu : u.order < d
      · rw [hV u hu, Pi.zero_apply, zero_mul, natDegree_zero]; exact Nat.zero_le _
      · have := hVd u (List.mem_cons_self ..)
        exact natDegree_mul_le.trans (by omega)
    · have := hY u (List.mem_cons_self ..)
      by_cases hd : orderList us < d
      · rw [linL_eq_zero Y V (fun w hw => hV w (by have := le_orderList_of_mem hw; omega)),
          mul_zero, natDegree_zero]
        exact Nat.zero_le _
      · exact natDegree_mul_le.trans (by omega)

/-! ## The ghost solution -/

mutual
/-- The solution of `P' = F + lin Y P`, `P(0) = 0`, by recursion on trees. -/
noncomputable def ghost (Y F : RTree → ℝ[X]) : RTree → ℝ[X]
  | node ts => J (F (node ts) + ghostL Y F ts)
/-- Helper for `ghost`: `linL Y (ghost Y F)`. -/
noncomputable def ghostL (Y F : RTree → ℝ[X]) : List RTree → ℝ[X]
  | [] => 0
  | u :: us => ghost Y F u * (us.map Y).prod + Y u * ghostL Y F us
end

theorem ghostL_eq (Y F : RTree → ℝ[X]) :
    ∀ ts : List RTree, ghostL Y F ts = linL Y (ghost Y F) ts
  | [] => by rw [ghostL, linL_nil]
  | u :: us => by rw [ghostL, linL_cons, ghostL_eq Y F us]

theorem ghost_eq (Y F : RTree → ℝ[X]) (t : RTree) :
    ghost Y F t = J (F t + lin Y (ghost Y F) t) := by
  cases t with
  | node ts => rw [ghost, ghostL_eq, lin_node]

theorem derivative_ghost (Y F : RTree → ℝ[X]) (t : RTree) :
    derivative (ghost Y F t) = F t + lin Y (ghost Y F) t := by
  rw [ghost_eq, derivative_J]

theorem eval_zero_ghost (Y F : RTree → ℝ[X]) (t : RTree) : (ghost Y F t).eval 0 = 0 := by
  rw [ghost_eq, eval_zero_J]

theorem ghost_agree_zero (Y : RTree → ℝ[X]) {F : RTree → ℝ[X]} {d : ℕ} (hF : Agree d F 0) :
    Agree d (ghost Y F) 0 := by
  intro t
  induction t using tree_ind with
  | h ts ih =>
    intro ht
    show ghost Y F (node ts) = 0
    rw [ghost_eq, lin_node,
      linL_eq_zero _ _ (fun u hu => ih u hu (by have := order_lt_of_mem (ts := ts) hu; omega)), hF _ ht]
    simp [J_zero]

/-- Uniqueness: a solution of the ghost equation on trees with fewer than `m` vertices agrees
with `ghost` there. -/
theorem ghost_unique (Y F P : RTree → ℝ[X]) {m : ℕ}
    (h : ∀ t : RTree, t.order < m → (P t).eval 0 = 0 ∧ derivative (P t) = F t + lin Y P t) :
    Agree m P (ghost Y F) := by
  intro t
  induction t using tree_ind with
  | h ts ih =>
    intro ht
    obtain ⟨h0, h1⟩ := h _ ht
    have hl : lin Y P (node ts) = lin Y (ghost Y F) (node ts) :=
      linL_congr (fun _ _ => rfl) (fun u hu => ih u hu (by have := order_lt_of_mem (ts := ts) hu; omega))
    rw [← J_derivative_of_eval_zero h0, h1, hl, ← ghost_eq]

theorem ghost_sub (Y F G : RTree → ℝ[X]) (t : RTree) :
    ghost Y (fun u => F u - G u) t = ghost Y F t - ghost Y G t := by
  induction t using tree_ind with
  | h ts ih =>
    rw [ghost_eq, ghost_eq Y F, ghost_eq Y G, ← J_sub, lin_node, lin_node, lin_node,
      linL_congr (fun _ _ => rfl) ih, linL_sub]
    congr 1
    beta_reduce
    ring

theorem ghost_congr (Y : RTree → ℝ[X]) {F G : RTree → ℝ[X]} {m : ℕ} (h : Agree m F G) :
    Agree m (ghost Y F) (ghost Y G) := by
  intro t
  induction t using tree_ind with
  | h ts ih =>
    intro ht
    rw [ghost_eq, ghost_eq Y G, h _ ht, lin_node, lin_node,
      linL_congr (fun _ _ => rfl) (fun u hu => ih u hu (by have := order_lt_of_mem (ts := ts) hu; omega))]

theorem natDegree_ghost_le {Y F : RTree → ℝ[X]} (hY : ∀ u, (Y u).natDegree ≤ u.order) {D d : ℕ}
    (hFD : ∀ t, (F t).natDegree ≤ D) (hF : Agree d F 0) (t : RTree) :
    (ghost Y F t).natDegree ≤ D + 1 + (t.order - d) := by
  induction t using tree_ind with
  | h ts ih =>
    rw [ghost_eq, lin_node, order_node']
    refine (natDegree_J_le _).trans ?_
    have hF' := hFD (node ts)
    by_cases hd : orderList ts < d
    · rw [linL_eq_zero _ _ (fun u hu => ghost_agree_zero Y hF u
        (by have := le_orderList_of_mem hu; omega)), add_zero]
      omega
    · have hL := natDegree_linL_le (Y := Y) (V := ghost Y F) (E := D + 1) (us := ts)
        (ghost_agree_zero Y hF) (fun u _ => hY u) ih
      have h2 : (F (node ts) + linL Y (ghost Y F) ts).natDegree ≤ D + 1 + (orderList ts - d) :=
        (natDegree_add_le _ _).trans (max_le (hF'.trans (by omega)) hL)
      omega

end RK9Growth.Up
