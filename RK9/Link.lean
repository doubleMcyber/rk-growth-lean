import RK9.Statement
import RK9.Tree0

/-!
# Link between `RTree` (the frozen statement) and `T0` (the kernel checker's copy)

* `toT0`, `ofT0`: mutually inverse translations; order and density are preserved.
* `T0.tcmp` is a strict total order up to equality (`tcmp_eq_iff`, `tcmp_swap`, `tcmp_lt_trans`),
  so `T0.isort` is a sorting function for the relation `T0.Le` (`isort_eq` identifies it with
  `List.insertionSort`), and permuted lists have the same sorted form (`isort_eq_of_perm`).
* Canonical forms keep order, density and every stage weight (`stageWeight_canon`).
* `T0.mem_planeF`: every plane tree `k` lies in `T0.planeF N k.order` as soon as
  `2 * k.order ≤ N + 1`. (The bound is tight for chains: `planeF` spends one unit of fuel per
  tree level and one per list cell, so `k.order ≤ N` is NOT enough, e.g. `planeF 2 2 = []`.)
-/

namespace RK9

/-! ## Translations -/

mutual
/-- `RTree` to `T0`, constructor for constructor. -/
def toT0 : RTree → T0
  | .node ts => .node (toT0L ts)
/-- List version of `toT0`. -/
def toT0L : List RTree → List T0
  | [] => []
  | t :: ts => toT0 t :: toT0L ts
end

mutual
/-- `T0` to `RTree`, constructor for constructor. -/
def ofT0 : T0 → RTree
  | .node ts => .node (ofT0L ts)
/-- List version of `ofT0`. -/
def ofT0L : List T0 → List RTree
  | [] => []
  | t :: ts => ofT0 t :: ofT0L ts
end

mutual
theorem ofT0_toT0 : ∀ t : RTree, ofT0 (toT0 t) = t
  | .node ts => by rw [toT0, ofT0, ofT0L_toT0L ts]
theorem ofT0L_toT0L : ∀ ts : List RTree, ofT0L (toT0L ts) = ts
  | [] => rfl
  | t :: ts => by rw [toT0L, ofT0L, ofT0_toT0 t, ofT0L_toT0L ts]
end

mutual
theorem toT0_ofT0 : ∀ k : T0, toT0 (ofT0 k) = k
  | .node ks => by rw [ofT0, toT0, toT0L_ofT0L ks]
theorem toT0L_ofT0L : ∀ ks : List T0, toT0L (ofT0L ks) = ks
  | [] => rfl
  | k :: ks => by rw [ofT0L, toT0L, toT0_ofT0 k, toT0L_ofT0L ks]
end

theorem toT0L_eq_map : ∀ ts : List RTree, toT0L ts = ts.map toT0
  | [] => rfl
  | t :: ts => by rw [toT0L, List.map_cons, toT0L_eq_map ts]

theorem ofT0L_eq_map : ∀ ks : List T0, ofT0L ks = ks.map ofT0
  | [] => rfl
  | k :: ks => by rw [ofT0L, List.map_cons, ofT0L_eq_map ks]

mutual
theorem order_ofT0 : ∀ k : T0, (ofT0 k).order = k.order
  | .node ks => by rw [ofT0, RTree.order, T0.order, orderList_ofT0L ks]
theorem orderList_ofT0L : ∀ ks : List T0, RTree.orderList (ofT0L ks) = T0.orderList ks
  | [] => rfl
  | k :: ks => by rw [ofT0L, RTree.orderList, T0.orderList, order_ofT0 k, orderList_ofT0L ks]
end

mutual
theorem density_ofT0 : ∀ k : T0, (ofT0 k).density = k.density
  | .node ks => by
    rw [ofT0, RTree.density, T0.density, orderList_ofT0L ks, densityList_ofT0L ks]
theorem densityList_ofT0L : ∀ ks : List T0, RTree.densityList (ofT0L ks) = T0.densityList ks
  | [] => rfl
  | k :: ks => by
    rw [ofT0L, RTree.densityList, T0.densityList, density_ofT0 k, densityList_ofT0L ks]
end

theorem order_toT0 (t : RTree) : (toT0 t).order = t.order := by
  have h := order_ofT0 (toT0 t)
  rw [ofT0_toT0] at h
  exact h.symm

theorem density_toT0 (t : RTree) : (toT0 t).density = t.density := by
  have h := density_ofT0 (toT0 t)
  rw [ofT0_toT0] at h
  exact h.symm

namespace T0

/-! ## The comparison `tcmp` -/

theorem lcmp_cons_of_eq {t u : T0} {ts us : List T0} (h : tcmp t u = .eq) :
    lcmp (t :: ts) (u :: us) = lcmp ts us := by
  simp only [lcmp, h]

theorem lcmp_cons_of_ne {t u : T0} {ts us : List T0} (h : tcmp t u ≠ .eq) :
    lcmp (t :: ts) (u :: us) = tcmp t u := by
  cases hc : tcmp t u <;> simp only [lcmp, hc]
  exact absurd hc h

mutual
theorem tcmp_refl : ∀ a : T0, tcmp a a = .eq
  | .node ts => by rw [tcmp]; exact lcmp_refl ts
theorem lcmp_refl : ∀ ts : List T0, lcmp ts ts = .eq
  | [] => rfl
  | t :: ts => by rw [lcmp_cons_of_eq (tcmp_refl t)]; exact lcmp_refl ts
end

mutual
theorem eq_of_tcmp : ∀ a b : T0, tcmp a b = .eq → a = b
  | .node ts, .node us, h => by
    rw [tcmp] at h
    rw [eq_of_lcmp ts us h]
theorem eq_of_lcmp : ∀ ts us : List T0, lcmp ts us = .eq → ts = us
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [lcmp] at h
  | _ :: _, [], h => by simp [lcmp] at h
  | t :: ts, u :: us, h => by
    by_cases hc : tcmp t u = .eq
    · rw [lcmp_cons_of_eq hc] at h
      rw [eq_of_tcmp t u hc, eq_of_lcmp ts us h]
    · rw [lcmp_cons_of_ne hc] at h
      exact absurd h hc
end

theorem tcmp_eq_iff {a b : T0} : tcmp a b = .eq ↔ a = b :=
  ⟨eq_of_tcmp a b, fun h => h ▸ tcmp_refl a⟩

mutual
theorem tcmp_swap : ∀ a b : T0, tcmp b a = (tcmp a b).swap
  | .node ts, .node us => by rw [tcmp, tcmp]; exact lcmp_swap ts us
theorem lcmp_swap : ∀ ts us : List T0, lcmp us ts = (lcmp ts us).swap
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | t :: ts, u :: us => by
    by_cases hc : tcmp t u = .eq
    · have hc' : tcmp u t = .eq := by
        have e := tcmp_swap t u
        rw [hc] at e
        exact e
      rw [lcmp_cons_of_eq hc, lcmp_cons_of_eq hc']
      exact lcmp_swap ts us
    · have hc' : tcmp u t ≠ .eq := by
        rw [tcmp_swap t u]
        revert hc
        generalize tcmp t u = o
        cases o <;> decide
      rw [lcmp_cons_of_ne hc, lcmp_cons_of_ne hc', tcmp_swap t u]
end

mutual
theorem tcmp_lt_trans : ∀ a b c : T0, tcmp a b = .lt → tcmp b c = .lt → tcmp a c = .lt
  | .node ts, .node us, .node vs, h1, h2 => by
    rw [tcmp] at h1 h2 ⊢
    exact lcmp_lt_trans ts us vs h1 h2
theorem lcmp_lt_trans :
    ∀ ts us vs : List T0, lcmp ts us = .lt → lcmp us vs = .lt → lcmp ts vs = .lt
  | [], [], _, h1, _ => by simp [lcmp] at h1
  | [], _ :: _, [], _, h2 => by simp [lcmp] at h2
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by simp [lcmp] at h1
  | _ :: _, _ :: _, [], _, h2 => by simp [lcmp] at h2
  | t :: ts, u :: us, v :: vs, h1, h2 => by
    by_cases e1 : tcmp t u = .eq
    · have htu := eq_of_tcmp t u e1
      subst u
      rw [lcmp_cons_of_eq e1] at h1
      by_cases e2 : tcmp t v = .eq
      · rw [lcmp_cons_of_eq e2] at h2 ⊢
        exact lcmp_lt_trans ts us vs h1 h2
      · rw [lcmp_cons_of_ne e2] at h2 ⊢
        exact h2
    · rw [lcmp_cons_of_ne e1] at h1
      by_cases e2 : tcmp u v = .eq
      · have huv := eq_of_tcmp u v e2
        subst v
        rw [lcmp_cons_of_ne e1]
        exact h1
      · rw [lcmp_cons_of_ne e2] at h2
        have h3 := tcmp_lt_trans t u v h1 h2
        have e3 : tcmp t v ≠ .eq := by rw [h3]; decide
        rw [lcmp_cons_of_ne e3]
        exact h3
end

/-! ## Sorting -/

/-- The sorting relation `tle` as a proposition. -/
def Le (a b : T0) : Prop := tle a b = true

instance : DecidableRel Le := fun a b => inferInstanceAs (Decidable (tle a b = true))

theorem le_iff {a b : T0} : Le a b ↔ tcmp a b ≠ .gt := by
  unfold Le tle
  generalize tcmp a b = o
  cases o <;> decide

instance : Std.Total Le where
  total a b := by
    rw [le_iff, le_iff, tcmp_swap a b]
    generalize tcmp a b = o
    cases o <;> decide

instance : Std.Antisymm Le where
  antisymm a b h1 h2 := by
    rw [le_iff] at h1 h2
    rw [tcmp_swap a b] at h2
    apply eq_of_tcmp
    revert h1 h2
    generalize tcmp a b = o
    cases o <;> decide

theorem lt_or_eq_of_ne_gt {x y : T0} (h : tcmp x y ≠ .gt) : tcmp x y = .lt ∨ x = y := by
  by_cases he : tcmp x y = .eq
  · exact .inr (eq_of_tcmp x y he)
  · left
    revert h he
    generalize tcmp x y = o
    cases o <;> decide

instance : IsTrans T0 Le where
  trans a b c h1 h2 := by
    rw [le_iff] at h1 h2 ⊢
    rcases lt_or_eq_of_ne_gt h1 with h1' | rfl
    · rcases lt_or_eq_of_ne_gt h2 with h2' | rfl
      · rw [tcmp_lt_trans a b c h1' h2']
        decide
      · exact h1
    · exact h2

theorem ins_eq (a : T0) : ∀ l, ins a l = List.orderedInsert Le a l
  | [] => rfl
  | b :: l => by
    rw [ins, List.orderedInsert_cons, ins_eq a l]
    by_cases h : tle a b = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
        ite_eq_left_of_eq_true _ _ (eq_true (show Le a b from h))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
        ite_eq_right_of_eq_false _ _ (eq_false (show ¬ Le a b from h))]

theorem isort_eq : ∀ l, isort l = List.insertionSort Le l
  | [] => rfl
  | b :: l => by rw [isort, List.insertionSort_cons, isort_eq l, ins_eq]

theorem isort_perm (l : List T0) : (isort l).Perm l := by
  rw [isort_eq]
  exact List.perm_insertionSort ..

theorem isort_pairwise (l : List T0) : (isort l).Pairwise Le := by
  rw [isort_eq]
  exact List.pairwise_insertionSort ..

theorem isort_eq_of_perm {l₁ l₂ : List T0} (h : l₁.Perm l₂) : isort l₁ = isort l₂ :=
  List.Perm.eq_of_pairwise' (isort_pairwise l₁) (isort_pairwise l₂)
    (((isort_perm l₁).trans h).trans (isort_perm l₂).symm)

/-! ## Canonical forms keep order and density -/

theorem canonL_eq_map : ∀ ks : List T0, canonL ks = ks.map canon
  | [] => rfl
  | k :: ks => by rw [canonL, List.map_cons, canonL_eq_map ks]

theorem orderList_perm {l₁ l₂ : List T0} (h : l₁.Perm l₂) : orderList l₁ = orderList l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [orderList, ih]
  | swap x y l => simp only [orderList]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem densityList_perm {l₁ l₂ : List T0} (h : l₁.Perm l₂) :
    densityList l₁ = densityList l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [densityList, ih]
  | swap x y l => simp only [densityList]; ring
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

mutual
theorem order_canon : ∀ k : T0, (canon k).order = k.order
  | .node ks => by
    simp only [canon, order]
    rw [orderList_perm (isort_perm _), orderList_canonL ks]
theorem orderList_canonL : ∀ ks : List T0, orderList (canonL ks) = orderList ks
  | [] => rfl
  | k :: ks => by simp only [canonL, orderList]; rw [order_canon k, orderList_canonL ks]
end

mutual
theorem density_canon : ∀ k : T0, (canon k).density = k.density
  | .node ks => by
    simp only [canon, density]
    rw [orderList_perm (isort_perm _), orderList_canonL ks, densityList_perm (isort_perm _),
      densityList_canonL ks]
theorem densityList_canonL : ∀ ks : List T0, densityList (canonL ks) = densityList ks
  | [] => rfl
  | k :: ks => by simp only [canonL, densityList]; rw [density_canon k, densityList_canonL ks]
end

/-! ## Completeness of `planeF` -/

theorem order_pos : ∀ k : T0, 0 < k.order
  | .node _ => by rw [order]; omega

mutual
theorem mem_planeF_of_le : ∀ (k : T0) (N : Nat), 2 * k.order ≤ N + 1 → k ∈ planeF N k.order
  | .node ks, N, h => by
    rw [order] at h ⊢
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [planeF]
    exact List.mem_map.2 ⟨ks, mem_listsF_of_le ks N' (by omega), rfl⟩
theorem mem_listsF_of_le :
    ∀ (ks : List T0) (F : Nat), 2 * orderList ks ≤ F → ks ∈ listsF F (orderList ks)
  | [], F, _ => by simp [orderList, listsF]
  | t :: rest, F, h => by
    have ht0 := order_pos t
    rw [orderList] at h
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    obtain ⟨k, hk⟩ : ∃ k, t.order = k + 1 := ⟨t.order - 1, by omega⟩
    have ht := mem_planeF_of_le t F' (by omega)
    have hr := mem_listsF_of_le rest F' (by omega)
    have e : orderList (t :: rest) = (k + orderList rest) + 1 := by rw [orderList]; omega
    rw [e, listsF, List.mem_flatMap]
    refine ⟨k, List.mem_range.2 (by omega), List.mem_flatMap.2 ⟨t, by rw [← hk]; exact ht, ?_⟩⟩
    rw [Nat.add_sub_cancel_left]
    exact List.mem_map.2 ⟨rest, hr, rfl⟩
end

/-- Item 6, corrected: `planeF N n` contains every plane tree with `n` vertices once
`2 * n ≤ N + 1` (so `planeF 17` is complete up to 9 vertices; `planeF 9` is not). -/
theorem mem_planeF {k : T0} {N : Nat} (h : 2 * k.order ≤ N + 1) : k ∈ planeF N k.order :=
  mem_planeF_of_le k N h

/-- The form used by a checker that enumerates `planeF (2 * N) n` for `n ≤ N`. -/
theorem mem_planeF_two_mul {k : T0} {N : Nat} (h : k.order ≤ N) :
    k ∈ planeF (2 * N) k.order :=
  mem_planeF_of_le k (2 * N) (by omega)

end T0

/-! ## Canonical forms keep stage weights -/

section Weights

variable {s : ℕ}

theorem stageWeightList_perm (A : Matrix (Fin s) (Fin s) ℝ) {ts us : List RTree}
    (h : ts.Perm us) (i : Fin s) : stageWeightList A ts i = stageWeightList A us i := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [stageWeightList, ih]
  | swap x y l => simp only [stageWeightList]; ring
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

mutual
theorem stageWeight_canon (A : Matrix (Fin s) (Fin s) ℝ) :
    ∀ (k : T0) (i : Fin s), stageWeight A (ofT0 (T0.canon k)) i = stageWeight A (ofT0 k) i
  | .node ks, i => by
    simp only [T0.canon, ofT0, stageWeight]
    have hp : (ofT0L (T0.isort (T0.canonL ks))).Perm (ofT0L (T0.canonL ks)) := by
      rw [ofT0L_eq_map, ofT0L_eq_map]
      exact (T0.isort_perm _).map ofT0
    rw [stageWeightList_perm A hp i]
    exact stageWeightList_canonL A ks i
theorem stageWeightList_canonL (A : Matrix (Fin s) (Fin s) ℝ) :
    ∀ (ks : List T0) (i : Fin s),
      stageWeightList A (ofT0L (T0.canonL ks)) i = stageWeightList A (ofT0L ks) i
  | [], _ => rfl
  | k :: ks, i => by
    simp only [T0.canonL, ofT0L, stageWeightList, stageWeight_canon A k]
    rw [stageWeightList_canonL A ks i]
end

end Weights

theorem order_ofT0_canon (k : T0) : (ofT0 (T0.canon k)).order = k.order := by
  rw [order_ofT0, T0.order_canon]

theorem density_ofT0_canon (k : T0) : (ofT0 (T0.canon k)).density = k.density := by
  rw [density_ofT0, T0.density_canon]

end RK9

#print axioms RK9.ofT0_toT0
#print axioms RK9.toT0_ofT0
#print axioms RK9.order_ofT0
#print axioms RK9.density_ofT0
#print axioms RK9.T0.tcmp_eq_iff
#print axioms RK9.T0.isort_perm
#print axioms RK9.T0.isort_eq_of_perm
#print axioms RK9.stageWeight_canon
#print axioms RK9.T0.order_canon
#print axioms RK9.T0.density_canon
#print axioms RK9.T0.mem_planeF
