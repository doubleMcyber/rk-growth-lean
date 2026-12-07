import Mathlib

/-!
# A 13-stage explicit Runge-Kutta method of order 9: the statement

This file fixes the definitions and the claims, as propositions (`MainClaim` and the sanity
claims). It contains no proofs. `RK9/Main.lean` proves each claim by a theorem whose type is
literally the proposition defined here, and prints the axioms used.

Conventions.
* A rooted tree is a root together with the list of its child subtrees (`RTree.node`).
  Children are stored in a list, so `RTree` is the type of plane (ordered) rooted trees.
  Every quantity below (order, density, elementary weight) is invariant under reordering
  children, so "for every `RTree` with at most `p` vertices" is the same requirement as
  "for every rooted tree with at most `p` vertices" in the usual unordered sense.
  `RTree.Iso` is the usual isomorphism of rooted trees (reorder children at any vertex).
* An `s`-stage Runge-Kutta tableau is a matrix `A : Matrix (Fin s) (Fin s) ℝ` and a weight
  vector `b : Fin s → ℝ`; stage `i` of the usual 1-based notation is `i - 1` here, so
  `A i j` is `a_{i+1, j+1}`. The nodes are `c = A 1` (row sums); this convention is built into
  the recursion for the stage weights, where a leaf child contributes `∑ j, A i j = c_i`.
* Explicit: `A i j = 0` whenever `j ≥ i` (strictly lower triangular).
* Stage weight: `Φ_i(t) = ∏_{u child of t} (∑_j a_ij Φ_j(u))`, so `Φ_i(leaf) = 1`.
  Elementary weight: `Φ(t) = ∑_i b_i Φ_i(t)`. Density: `γ(t) = |t| ∏_{u child of t} γ(u)`.
  The method has order `p` when `Φ(t) = 1 / γ(t)` for every tree with `|t| ≤ p`
  (Butcher's order conditions).
-/

namespace RK9

/-- A rooted tree: a root with a list of child subtrees. `node []` is the one-vertex tree. -/
inductive RTree : Type
  | node : List RTree → RTree

namespace RTree

mutual
/-- `order t = |t|`, the number of vertices. -/
def order : RTree → ℕ
  | node ts => orderList ts + 1
/-- Total number of vertices of a list of trees. -/
def orderList : List RTree → ℕ
  | [] => 0
  | t :: ts => order t + orderList ts
end

mutual
/-- `density t = γ(t) = |t| * ∏ γ(child)`. -/
def density : RTree → ℕ
  | node ts => (orderList ts + 1) * densityList ts
/-- Product of the densities of a list of trees. -/
def densityList : List RTree → ℕ
  | [] => 1
  | t :: ts => density t * densityList ts
end

/-- Isomorphism of rooted trees: the smallest equivalence relation that allows reordering the
children of a vertex and replacing a child (and the other children) by isomorphic ones. -/
inductive Iso : RTree → RTree → Prop
  | refl (t : RTree) : Iso t t
  | symm {t u : RTree} : Iso t u → Iso u t
  | trans {t u v : RTree} : Iso t u → Iso u v → Iso t v
  | perm {ts us : List RTree} : ts.Perm us → Iso (node ts) (node us)
  | cons {t u : RTree} {ts us : List RTree} :
      Iso t u → Iso (node ts) (node us) → Iso (node (t :: ts)) (node (u :: us))

end RTree

open RTree

section Weights

variable {s : ℕ}

mutual
/-- Stage weight `Φ_i(t) = ∏_{u child of t} (∑_j A i j * Φ_j(u))`. -/
def stageWeight (A : Matrix (Fin s) (Fin s) ℝ) : RTree → Fin s → ℝ
  | node ts, i => stageWeightList A ts i
/-- `∏_{u ∈ ts} (∑_j A i j * Φ_j(u))`. -/
def stageWeightList (A : Matrix (Fin s) (Fin s) ℝ) : List RTree → Fin s → ℝ
  | [], _ => 1
  | u :: us, i => (∑ j, A i j * stageWeight A u j) * stageWeightList A us i
end

/-- Elementary weight `Φ(t) = ∑_i b_i Φ_i(t)`. -/
def elementaryWeight (A : Matrix (Fin s) (Fin s) ℝ) (b : Fin s → ℝ) (t : RTree) : ℝ :=
  ∑ i, b i * stageWeight A t i

/-- The tableau is explicit: `A` is strictly lower triangular. -/
def IsExplicit (A : Matrix (Fin s) (Fin s) ℝ) : Prop :=
  ∀ i j : Fin s, i ≤ j → A i j = 0

/-- The method `(A, b)` (with `c = A 1`) satisfies every order condition for trees with at most
`p` vertices. -/
def HasOrder (A : Matrix (Fin s) (Fin s) ℝ) (b : Fin s → ℝ) (p : ℕ) : Prop :=
  ∀ t : RTree, t.order ≤ p → elementaryWeight A b t = 1 / (t.density : ℝ)

end Weights

/-! ## Main theorem -/

/-- There is an explicit 13-stage Runge-Kutta method with real coefficients that satisfies every
order condition for rooted trees with at most 9 vertices. -/
def MainClaim : Prop :=
  ∃ (A : Matrix (Fin 13) (Fin 13) ℝ) (b : Fin 13 → ℝ), IsExplicit A ∧ HasOrder A b 9

/-- Optional strengthening ("order exactly 9"): the same method also violates some order-10
condition. -/
def MainClaimExact : Prop :=
  ∃ (A : Matrix (Fin 13) (Fin 13) ℝ) (b : Fin 13 → ℝ),
    IsExplicit A ∧ HasOrder A b 9 ∧ ¬ HasOrder A b 10

/-! ## Sanity theorems -/

/-- Up to isomorphism there are 486 rooted trees with at most 9 vertices, and their numbers by
size are 1, 1, 2, 4, 9, 20, 48, 115, 286 (OEIS A000081). -/
def TreeCountClaim : Prop :=
    ∃ L : List RTree, L.length = 486 ∧ (∀ t ∈ L, t.order ≤ 9) ∧
      L.Pairwise (fun t u => ¬ Iso t u) ∧ (∀ t : RTree, t.order ≤ 9 → ∃ u ∈ L, Iso t u) ∧
      (List.range 9).map (fun n => (L.filter (fun t => t.order = n + 1)).length) =
        [1, 1, 2, 4, 9, 20, 48, 115, 286]

/-- Classical fourth-order Runge-Kutta method. -/
noncomputable def rk4A : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0; 1/2, 0, 0, 0; 0, 1/2, 0, 0; 0, 0, 1, 0]

/-- Weights of the classical fourth-order method. -/
noncomputable def rk4b : Fin 4 → ℝ := ![1/6, 1/3, 1/3, 1/6]

/-- Classical RK4 is explicit and satisfies every order condition up to order 4. -/
def RK4Order4Claim : Prop := IsExplicit rk4A ∧ HasOrder rk4A rk4b 4

/-- Classical RK4 violates some order condition of order 5. -/
def RK4NotOrder5Claim : Prop := ¬ HasOrder rk4A rk4b 5

end RK9
