# Explicit Runge-Kutta methods of order p need Θ(p^{3/2}) stages: Lean 4 proofs

This repository contains a Lean 4 and Mathlib proof that the least number of stages a(p) of an
explicit Runge-Kutta method with real coefficients of order p (OEIS A187102) grows like
p^{3/2}. It is the formal companion to the paper

> Marlon Moenius, *Explicit Runge-Kutta methods of order p need Theta(p^{3/2}) stages*, Zenodo,
> 2026. https://doi.org/10.5281/zenodo.24887326

## What is proved

Lower bound. Every explicit real s-stage method of order p satisfies
s ≥ (2/(3√8)) d^{3/2} - 5d/4 with d = ⌊(p-1)/2⌋. Consequences: p^3 ≤ 576 s^2 for p ≥ 256, and
for every ε > 0 and all large p, s ≥ (1/12 - ε) p^{3/2}. The proof separates polynomials of
degree up to d by tree profiles and bounds a rank through a matrix inequality for diagonal
commutators.

Upper bound. For every p ≥ 1 there is an explicit method of order p with rational coefficients
and at most 201 p^{3/2} stages, and for every ε > 0 and all large p one with at most
(53 + ε) p^{3/2} stages. The proof is a construction: a recursive solver for the order
conditions on B-series of plane rooted trees, with a schedule of lifts whose stage count is
bounded explicitly.

Together these give a(p) = Θ(p^{3/2}), stated both directly and as Mathlib's
`Asymptotics.IsTheta`. The repository also proves a(1) = 1, a(2) = 2, a(3) = 3 and a(4) = 4.

### Main theorems

| Lean name | type | file |
| --- | --- | --- |
| `RK9Growth.Up.growthFull` | `GrowthFullClaim` | `GrowLean/Up/Main.lean` |
| `RK9Growth.Pivot.growthLowerFinite` | `GrowthLowerFiniteClaim` | `GrowLean/Pivot.lean` |
| `RK9Growth.Pivot.growthLowerInt` | `GrowthLowerIntClaim` | `GrowLean/Pivot.lean` |
| `RK9Growth.Pivot.growthLower` | `GrowthLowerClaim` | `GrowLean/Pivot.lean` |
| `RK9Growth.Up.growthLowerLiminf` | `GrowthLowerLiminfClaim` | `GrowLean/Up/Main.lean` |
| `RK9Growth.Up.growthUpper` | `GrowthUpperClaim` | `GrowLean/Up/Lift.lean` |
| `RK9Growth.Up.growthUpperNat` | `GrowthUpperNatClaim` | `GrowLean/Up/Main.lean` |
| `RK9Growth.Up.growthUpperRational` | `GrowthUpperRationalClaim` | `GrowLean/Up/Lift.lean` |
| `RK9Growth.Up.growthUpperAsym` | `GrowthUpperAsymClaim` | `GrowLean/Up/Lift.lean` |
| `RK9Growth.Up.theta` | `ThetaClaim` | `GrowLean/Up/Main.lean` |
| `RK9Growth.Up.thetaAsymptotics` | `ThetaAsymptoticsClaim` | `GrowLean/Up/Main.lean` |
| `RK9Growth.Up.growthFullV1` | `GrowthFullClaimV1` | `GrowLean/Up/Main.lean` |
| `RK9Growth.Up.orderStagesNonempty` | `OrderStagesNonemptyClaim` | `GrowLean/Up/Main.lean` |
| `RK9Growth.Small.smallValues` | `SmallValuesClaim` | `GrowLean/Small.lean` |

`scripts/Axioms.lean` checks each theorem against its frozen type with an `example` and prints its
axioms. `KnownValuesClaim` (the literature values a(5) to a(8)) is stated for reference only and
is not proved.

### The statements

The claims are defined in `GrowLean/Statement.lean`, which contains no proofs. It builds on two
statement files shared with the a(9) = 13 formalization, `RK9/Statement.lean` (rooted trees,
elementary weights, `IsExplicit`, `HasOrder`) and `RK9Lower/Statement.lean` (`OrderStages`).
All three are frozen; their SHA-256 hashes are in `FREEZE.md` and `FREEZE.sha256`, and the check
script verifies them before it builds anything. The docstring of `GrowLean/Statement.lean` refers
to internal working notes and folders by name; those are not part of this repository, and the
file is kept byte for byte so that its hash still matches.

The basic definitions, quoted from the frozen files:

```lean
-- RK9/Statement.lean
def IsExplicit (A : Matrix (Fin s) (Fin s) ℝ) : Prop :=
  ∀ i j : Fin s, i ≤ j → A i j = 0

def HasOrder (A : Matrix (Fin s) (Fin s) ℝ) (b : Fin s → ℝ) (p : ℕ) : Prop :=
  ∀ t : RTree, t.order ≤ p → elementaryWeight A b t = 1 / (t.density : ℝ)

-- RK9Lower/Statement.lean
def OrderStages (p : ℕ) : Set ℕ :=
  {s | ∃ (A : Matrix (Fin s) (Fin s) ℝ) (b : Fin s → ℝ), IsExplicit A ∧ HasOrder A b p}
```

The stage weights use nodes `c = A 1`. The main claims, quoted from `GrowLean/Statement.lean`:

```lean
noncomputable def a (p : ℕ) : ℕ := sInf (OrderStages p)

def halfDeg (p : ℕ) : ℕ := (p - 1) / 2

def GrowthLowerFiniteClaim : Prop :=
  ∀ p s : ℕ, s ∈ OrderStages p →
    2 / (3 * Real.sqrt 8) * (halfDeg p : ℝ) ^ ((3 : ℝ) / 2) - 5 * (halfDeg p : ℝ) / 4 ≤ (s : ℝ)

def GrowthLowerIntClaim : Prop :=
  ∀ p s : ℕ, 256 ≤ p → s ∈ OrderStages p → p ^ 3 ≤ 576 * s ^ 2

def GrowthLowerClaim : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ p s : ℕ, P ≤ p → s ∈ OrderStages p →
    (1 / 12 - ε) * (p : ℝ) ^ ((3 : ℝ) / 2) ≤ (s : ℝ)

def GrowthLowerLiminfClaim : Prop :=
  (1 : ℝ) / 12 ≤
    Filter.liminf (fun p : ℕ => (a p : ℝ) / (p : ℝ) ^ ((3 : ℝ) / 2)) Filter.atTop

def GrowthUpperClaim : Prop :=
  ∀ p : ℕ, 1 ≤ p → ∃ s ∈ OrderStages p, (s : ℝ) ≤ 201 * (p : ℝ) ^ ((3 : ℝ) / 2)

def GrowthUpperRationalClaim : Prop :=
  ∀ p : ℕ, 1 ≤ p → ∃ s : ℕ, (s : ℝ) ≤ 201 * (p : ℝ) ^ ((3 : ℝ) / 2) ∧
    ∃ (A : Matrix (Fin s) (Fin s) ℚ) (b : Fin s → ℚ),
      IsExplicit (A.map (fun x : ℚ => (x : ℝ))) ∧
        HasOrder (A.map (fun x : ℚ => (x : ℝ))) (fun i => (b i : ℝ)) p

def GrowthUpperAsymClaim : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ p : ℕ, P ≤ p →
    ∃ s ∈ OrderStages p, (s : ℝ) ≤ (53 + ε) * (p : ℝ) ^ ((3 : ℝ) / 2)

def ThetaClaim : Prop := GrowthLowerClaim ∧ GrowthUpperClaim

def GrowthFullClaim : Prop :=
  GrowthLowerFiniteClaim ∧ GrowthLowerIntClaim ∧ GrowthLowerClaim ∧ GrowthUpperRationalClaim ∧
    GrowthUpperAsymClaim

def ThetaAsymptoticsClaim : Prop :=
  Asymptotics.IsTheta Filter.atTop (fun p : ℕ => (a p : ℝ)) (fun p : ℕ => (p : ℝ) ^ ((3 : ℝ) / 2))
```

The remaining claims (`GrowthUpperNatClaim`, `GrowthFullClaimV1`, `OrderStagesNonemptyClaim`,
`SmallValuesClaim`) are in the same file. `GrowthLowerClaim` and the upper claims quantify over
`OrderStages p` directly and do not depend on the value `a p` would take if `OrderStages p` were
empty. The two claims stated with `a` are meaningful because `OrderStagesNonemptyClaim` is proved.

### Axioms

`#print axioms` for every theorem in the table lists only `propext`, `Classical.choice` and
`Quot.sound`, the standard axioms of Lean and Mathlib (`GrowLean/Up/Axioms.lean`, part of the
build, also prints the axioms of every theorem in `GrowLean/Up/`). There is no `sorry`, no
`admit`, no `axiom` declaration and no `native_decide` in the sources.

### Controls

`controls/` holds 21 deliberately wrong statements, such as a constant below what the
construction gives, a wrong Butcher tableau, or a lower bound shifted by 2. Each must be rejected
on its mathematical step, not because of a missing name or a parse error.
`GrowLean/Controls.lean` and `GrowLean/Up/Refute.lean` are in-library controls that prove some
too-strong variants of the claims false.

## Building

Versions: Lean `v4.35.0` (`lean-toolchain`) and Mathlib `v4.35.0`, commit
`56a005855ea17e0b0958f73ec801ae140b0a1679` (`lake-manifest.json`). No other dependency.

With [elan](https://github.com/leanprover/elan) installed:

```
lake exe cache get
lake build
lake env lean scripts/Axioms.lean
```

`bash scripts/check.sh` runs the whole check on Linux: frozen hashes, Mathlib cache, the build,
the axiom printout, a kernel replay of every module with `leanchecker`, a scan for `sorry`,
`admit`, `axiom` and `native_decide`, and all controls. It
prints `RESULT PASS` at the end. On macOS replace `sha256sum` by `shasum -a 256`.

Resources. On an 8-core Linux node with 32 GB, the full `scripts/check.sh` took about 15 minutes,
including the Mathlib download; `lake build` itself took under 4 minutes, and no process used more
than 7.5 GB of memory. The build prints a few dozen linter warnings; none affects the result.

## Layout

| path | content |
| --- | --- |
| `GrowLean/Statement.lean` | frozen growth statements |
| `RK9/Statement.lean`, `RK9Lower/Statement.lean` | frozen basic definitions |
| `RK9/`, `RK9Lower/Pad.lean` | tree enumeration and padding lemmas shared with the a(9) = 13 proof |
| `GrowLean/` | lower bound (`Profiles`, `Commutator`, `Local`, `Pivot`, `Arith`), basic facts, small values |
| `GrowLean/Up/` | upper bound (`Tree`, `Poly`, `Solver`, `Recover`, `Real`, `Solve`, `Lift`) and `Main` |
| `controls/` | statements that must fail |
| `scripts/` | `check.sh` and `Axioms.lean` |

## How this work was done

AI agents wrote the Lean code under the author's direction. Independent AI reviews checked the
frozen statements against the paper and, separately, the proofs: a blind review rebuilt the
library from an empty cache, replayed it in the kernel with `lean4checker`, checked the axioms
and wrote its own false variants. No human has reviewed the Lean code. The Lean kernel check is
the evidence; the statement files are the part a reader should check by hand.

## License and citation

Apache License 2.0, see `LICENSE` and `NOTICE`. Copyright 2026 Marlon Moenius.
To cite this work, cite the paper above (`CITATION.cff`).
