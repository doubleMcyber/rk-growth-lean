/-!
# A Mathlib-free copy of the tree type, for the kernel checker (core only)

`T0` mirrors `RK9.RTree` from `RK9/Statement.lean` constructor for constructor, with the same
`order` and `density` recursions. `RK9/Link.lean` proves the translation lemmas.

`tcmp` is the lexicographic order on plane trees (compare child lists lexicographically, a
shorter prefix first). `canon` sorts children recursively (ascending insertion sort for `tle`).
`planeF fuel n` lists the plane trees with `n` vertices (complete when `n ≤ fuel`).
-/

namespace RK9

inductive T0 : Type
  | node : List T0 → T0

namespace T0

mutual
def order : T0 → Nat
  | node ts => orderList ts + 1
def orderList : List T0 → Nat
  | [] => 0
  | t :: ts => order t + orderList ts
end

mutual
def density : T0 → Nat
  | node ts => (orderList ts + 1) * densityList ts
def densityList : List T0 → Nat
  | [] => 1
  | t :: ts => density t * densityList ts
end

mutual
def tcmp : T0 → T0 → Ordering
  | node ts, node us => lcmp ts us
def lcmp : List T0 → List T0 → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | t :: ts, u :: us =>
      match tcmp t u with
      | .eq => lcmp ts us
      | o => o
end

/-- The relation used for sorting children. -/
def tle (a b : T0) : Bool := tcmp a b != .gt

/-- Insert into an ascending list (same recursion as `List.orderedInsert`). -/
def ins (a : T0) : List T0 → List T0
  | [] => [a]
  | b :: l => if tle a b then a :: b :: l else b :: ins a l

/-- Insertion sort (same recursion as `List.insertionSort`). -/
def isort : List T0 → List T0
  | [] => []
  | b :: l => ins b (isort l)

mutual
def canon : T0 → T0
  | node ts => node (isort (canonL ts))
def canonL : List T0 → List T0
  | [] => []
  | t :: ts => canon t :: canonL ts
end

mutual
/-- Plane trees with exactly `n` vertices (fuel bounds the recursion). -/
def planeF : Nat → Nat → List T0
  | 0, _ => []
  | _ + 1, 0 => []
  | f + 1, n + 1 => (listsF f n).map node
/-- Lists of plane trees with `m` vertices in total. -/
def listsF : Nat → Nat → List (List T0)
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | f + 1, m + 1 =>
      (List.range (m + 1)).flatMap fun k =>
        (planeF f (k + 1)).flatMap fun t => (listsF f (m - k)).map (t :: ·)
end

end T0
end RK9
