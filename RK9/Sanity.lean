import RK9.Link
import RK9.Data
import RK9.KeysFacts

/-!
# Sanity theorems: the tree count (A000081 up to 9 vertices) and classical RK4

The finite facts about the 486 keys are kernel computations (`decide +kernel`) on `T0`.
`canon_mem_keys` (the canonical form of every tree with at most 9 vertices is a key) is proved
by induction on the tree from one finite check, `keys_pairs`: for keys `a`, `b` with
`|a| + |b| ≤ 9`, inserting `a` into the sorted child list of `b` gives a key. No plane-tree
enumeration is needed.
`hasOrder_of_keys` reduces `HasOrder A b p`, `p ≤ 9`, to the order conditions of the keys.
-/

namespace RK9.Sanity

open RK9 RK9.Check

/-! ## Consequences -/

theorem kLt_trans {a b c : T0} (h1 : KLt a b) (h2 : KLt b c) : KLt a c := by
  unfold KLt at *
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inr ⟨by omega, T0.tcmp_lt_trans a b c h1' h2'⟩

theorem kLt_irrefl (a : T0) : ¬ KLt a a := by
  unfold KLt
  rw [T0.tcmp_refl]
  intro h
  rcases h with h | ⟨_, h⟩
  · omega
  · exact absurd h (by decide)

theorem pairwise_of_sortedB : ∀ l : List T0, sortedB l = true → l.Pairwise KLt
  | [], _ => List.Pairwise.nil
  | [_], _ => by simp
  | a :: b :: l, h => by
    rw [sortedB, Bool.and_eq_true] at h
    have ih := pairwise_of_sortedB (b :: l) h.2
    have hab : KLt a b := of_decide_eq_true h.1
    refine List.Pairwise.cons ?_ ih
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact hab
    · exact kLt_trans hab ((List.pairwise_cons.1 ih).1 c hc)

theorem keys_pairwise : keys.Pairwise KLt := pairwise_of_sortedB keys keys_sorted

theorem canon_key {k : T0} (hk : k ∈ keys) : T0.canon k = k :=
  T0.eq_of_tcmp _ _ (of_decide_eq_true (List.all_eq_true.1 keys_canonical k hk))

theorem mem_of_inKeys {t : T0} (h : inKeys t = true) : t ∈ keys := by
  unfold inKeys at h
  obtain ⟨k', hk', he⟩ := List.any_eq_true.1 h
  rw [T0.eq_of_tcmp _ _ (of_decide_eq_true he)]
  exact hk'

theorem inKeys_of_pairsB {a : T0} :
    ∀ l : List T0, l.Pairwise KLt → pairsB a l = true →
      ∀ b ∈ l, a.order + b.order ≤ 9 → inKeys (nodeIns a b) = true
  | [], _, _, b, hb, _ => by simp at hb
  | c :: l, hl, h, b, hb, hab => by
    have hcb : c.order ≤ b.order := by
      rcases List.mem_cons.1 hb with rfl | hb
      · exact le_rfl
      · rcases (List.pairwise_cons.1 hl).1 b hb with h' | ⟨h', _⟩ <;> omega
    have hle : a.order + c.order ≤ 9 := by omega
    rw [pairsB, ite_eq_left_of_eq_true _ _ (eq_true hle), Bool.and_eq_true] at h
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h.1
    · exact inKeys_of_pairsB l (List.pairwise_cons.1 hl).2 h.2 b hb hab

theorem nodeIns_mem {a b : T0} (ha : a ∈ keys) (hb : b ∈ keys) (h : a.order + b.order ≤ 9) :
    nodeIns a b ∈ keys :=
  mem_of_inKeys (inKeys_of_pairsB keys keys_pairwise (List.all_eq_true.1 keys_pairs a ha) b hb h)

theorem leaf_mem : T0.node [] ∈ keys :=
  List.mem_of_mem_take (by rw [keys_take8]; simp : T0.node [] ∈ keys.take 8)

theorem node_isort_mem :
    ∀ cs : List T0, (∀ c ∈ cs, c ∈ keys) → T0.orderList cs ≤ 8 → T0.node (T0.isort cs) ∈ keys
  | [], _, _ => leaf_mem
  | c :: cs, h1, h2 => by
    rw [T0.orderList] at h2
    have ih := node_isort_mem cs (fun c' hc' => h1 c' (by simp [hc'])) (by omega)
    have hc : c ∈ keys := h1 c (by simp)
    have hn := nodeIns_mem hc ih (by rw [T0.order, T0.orderList_perm (T0.isort_perm cs)]; omega)
    rw [T0.isort]
    exact hn

mutual
/-- The canonical form of every tree with at most 9 vertices is a key. -/
theorem canon_mem_keys : ∀ t : T0, t.order ≤ 9 → T0.canon t ∈ keys
  | .node ks, h => by
    rw [T0.order] at h
    rw [T0.canon]
    apply node_isort_mem
    · exact canonL_mem ks (by omega)
    · rw [T0.orderList_canonL]; omega
theorem canonL_mem : ∀ ks : List T0, T0.orderList ks ≤ 8 → ∀ c ∈ T0.canonL ks, c ∈ keys
  | [], _ => by simp [T0.canonL]
  | k :: ks, h => by
    rw [T0.orderList] at h
    intro c hc
    rw [T0.canonL] at hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact canon_mem_keys k (by omega)
    · exact canonL_mem ks (by omega) c hc
end

theorem pairwise_ne_keys : keys.Pairwise (fun a b => a ≠ b) :=
  keys_pairwise.imp fun {a b} h hab => by subst hab; exact kLt_irrefl _ h

/-- Isomorphic trees have the same canonical form. -/
theorem canon_toT0_of_iso {t u : RTree} (h : RTree.Iso t u) :
    T0.canon (toT0 t) = T0.canon (toT0 u) := by
  induction h with
  | refl t => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | @perm ts us hp =>
    have hperm : (T0.canonL (toT0L ts)).Perm (T0.canonL (toT0L us)) := by
      rw [T0.canonL_eq_map, T0.canonL_eq_map, toT0L_eq_map, toT0L_eq_map]
      exact (hp.map toT0).map T0.canon
    simp only [toT0, T0.canon]
    rw [T0.isort_eq_of_perm hperm]
  | @cons t u ts us _ _ ih1 ih2 =>
    have e2 : T0.isort (T0.canonL (toT0L ts)) = T0.isort (T0.canonL (toT0L us)) := by
      have h2 := ih2
      rw [toT0, toT0, T0.canon, T0.canon] at h2
      exact T0.node.inj h2
    simp only [toT0, toT0L, T0.canon, T0.canonL, T0.isort, ih1, e2]

mutual
/-- Every tree is isomorphic to the tree of its canonical form. -/
theorem iso_canon : ∀ t : RTree, RTree.Iso t (ofT0 (T0.canon (toT0 t)))
  | .node ts => by
    have h1 := iso_canonL ts
    have hp : (ofT0L (T0.canonL (toT0L ts))).Perm (ofT0L (T0.isort (T0.canonL (toT0L ts)))) := by
      rw [ofT0L_eq_map, ofT0L_eq_map]
      exact ((T0.isort_perm _).map ofT0).symm
    rw [toT0, T0.canon, ofT0]
    exact h1.trans (RTree.Iso.perm hp)
theorem iso_canonL :
    ∀ ts : List RTree, RTree.Iso (.node ts) (.node (ofT0L (T0.canonL (toT0L ts))))
  | [] => by
    simp only [toT0L, T0.canonL, ofT0L]
    exact RTree.Iso.refl _
  | t :: ts => by
    rw [toT0L, T0.canonL, ofT0L]
    exact RTree.Iso.cons (iso_canon t) (iso_canonL ts)
end

/-! ## The tree count -/

theorem treeCount : TreeCountClaim := by
  refine ⟨keys.map ofT0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.length_map]
    exact keys_length
  · intro t ht
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ht
    rw [order_ofT0]
    exact of_decide_eq_true (List.all_eq_true.1 keys_order k hk)
  · rw [List.pairwise_map]
    refine pairwise_ne_keys.imp_of_mem ?_
    intro a b ha hb hab hiso
    apply hab
    have h := canon_toT0_of_iso hiso
    rw [toT0_ofT0, toT0_ofT0, canon_key ha, canon_key hb] at h
    exact h
  · intro t ht
    have hk := canon_mem_keys (toT0 t) (by rw [order_toT0]; exact ht)
    exact ⟨ofT0 (T0.canon (toT0 t)), List.mem_map.2 ⟨_, hk, rfl⟩, iso_canon t⟩
  · have e : ∀ n, ((keys.map ofT0).filter (fun t => t.order = n + 1)).length =
        (keys.filter (fun k => k.order = n + 1)).length := by
      intro n
      rw [List.filter_map, List.length_map]
      exact congrArg List.length
        (List.filter_congr fun k _ => by simp only [Function.comp_apply, order_ofT0])
    simp only [e]
    exact keys_counts

/-! ## Reduction of `HasOrder` to the keys -/

theorem hasOrder_of_keys {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) (b : Fin s → ℝ) (p : ℕ)
    (hp : p ≤ 9)
    (h : ∀ k ∈ keys, k.order ≤ p → elementaryWeight A b (ofT0 k) = 1 / (k.density : ℝ)) :
    HasOrder A b p := by
  intro t ht
  have hk := canon_mem_keys (toT0 t) (by rw [order_toT0]; omega)
  have e := h _ hk (by rw [T0.order_canon, order_toT0]; exact ht)
  have hden : (T0.canon (toT0 t)).density = t.density := by
    rw [T0.density_canon, density_toT0]
  have hsw : elementaryWeight A b (ofT0 (T0.canon (toT0 t))) = elementaryWeight A b t := by
    simp only [elementaryWeight, stageWeight_canon, ofT0_toT0]
  rw [← hsw, e, hden]

/-! ## Classical RK4 -/

theorem rk4_explicit : IsExplicit rk4A := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [rk4A]

theorem rk4Order4 : RK4Order4Claim := by
  refine ⟨rk4_explicit, hasOrder_of_keys rk4A rk4b 4 (by norm_num) ?_⟩
  intro k hk hk4
  have hk' : k ∈ keys.take 8 ++ keys.drop 8 := by rw [List.take_append_drop]; exact hk
  rcases List.mem_append.1 hk' with hk' | hk'
  · rw [keys_take8] at hk'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [elementaryWeight, stageWeight, stageWeightList, ofT0, ofT0L, T0.density,
        T0.densityList, T0.orderList, T0.order, Fin.sum_univ_four, rk4A, rk4b] <;> norm_num
  · have h4 := of_decide_eq_true (List.all_eq_true.1 keys_drop8 k hk')
    omega

theorem rk4NotOrder5 : RK4NotOrder5Claim := by
  intro h
  have h5 := h (.node [.node [], .node [], .node [], .node []]) (by decide)
  norm_num [elementaryWeight, stageWeight, stageWeightList, RTree.density, RTree.densityList,
    RTree.orderList, RTree.order, Fin.sum_univ_four, rk4A, rk4b] at h5

end RK9.Sanity

#print axioms RK9.Sanity.treeCount
#print axioms RK9.Sanity.rk4Order4
#print axioms RK9.Sanity.rk4NotOrder5
#print axioms RK9.Sanity.hasOrder_of_keys
