import RK9.Data

/-! Finite kernel checks on the 486 keys (`decide +kernel`), core Lean only, kept out of the
Mathlib-importing `RK9/Sanity.lean` so the two memory peaks do not add up. -/

namespace RK9.Sanity

open RK9 RK9.Check

/-! ## Finite checks on the keys -/

/-- `t` is (up to `tcmp`) one of the keys. -/
def inKeys (t : T0) : Bool := keys.any fun k => decide (T0.tcmp t k = .eq)

/-- The strict order in which the keys are listed: by size, then by `tcmp`. -/
def KLt (a b : T0) : Prop := a.order < b.order ∨ (a.order = b.order ∧ T0.tcmp a b = .lt)

instance : DecidableRel KLt := fun a b =>
  inferInstanceAs (Decidable (a.order < b.order ∨ (a.order = b.order ∧ T0.tcmp a b = .lt)))

/-- Consecutive entries are in `KLt` order. -/
def sortedB : List T0 → Bool
  | a :: b :: l => decide (KLt a b) && sortedB (b :: l)
  | _ => true

/-- Add `a` as a child of `b`, in sorted position. -/
def nodeIns (a : T0) : T0 → T0
  | .node bs => .node (T0.ins a bs)

/-- For each `b` in the list, up to the first one with `a.order + b.order > 9`, the tree
`nodeIns a b` is a key. -/
def pairsB (a : T0) : List T0 → Bool
  | [] => true
  | b :: l => if a.order + b.order ≤ 9 then inKeys (nodeIns a b) && pairsB a l else true

theorem keys_length : keys.length = 486 := by decide +kernel

theorem keys_order : keys.all (fun k => decide (k.order ≤ 9)) = true := by decide +kernel

theorem keys_canonical : keys.all (fun k => decide (T0.tcmp (T0.canon k) k = .eq)) = true := by
  decide +kernel

theorem keys_sorted : sortedB keys = true := by decide +kernel

theorem keys_counts :
    (List.range 9).map (fun n => (keys.filter (fun k => k.order = n + 1)).length) =
      [1, 1, 2, 4, 9, 20, 48, 115, 286] := by
  decide +kernel

theorem keys_pairs : keys.all (fun a => pairsB a keys) = true := by decide +kernel

theorem keys_take8 : keys.take 8 = [.node [], .node [.node []], .node [.node [], .node []],
    .node [.node [.node []]], .node [.node [], .node [], .node []],
    .node [.node [], .node [.node []]], .node [.node [.node [], .node []]],
    .node [.node [.node [.node []]]]] := rfl

theorem keys_drop8 : (keys.drop 8).all (fun k => decide (4 < k.order)) = true := by
  decide +kernel

end RK9.Sanity
