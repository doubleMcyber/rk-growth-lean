import GrowLean.Up.Main
import GrowLean.Small

/-!
Statement and axiom check for the main theorems. Run from the repository root after the build:

    lake env lean scripts/Axioms.lean

Each `example` fails to elaborate unless the theorem has exactly the frozen type.
Each `#print axioms` line must list only `propext`, `Classical.choice` and `Quot.sound`.
(`GrowLean/Up/Axioms.lean`, part of the build, prints the axioms of every theorem in `GrowLean/Up/`.)
-/

open RK9Growth in
example : GrowthLowerFiniteClaim := RK9Growth.Pivot.growthLowerFinite
open RK9Growth in
example : GrowthLowerIntClaim := RK9Growth.Pivot.growthLowerInt
open RK9Growth in
example : GrowthLowerClaim := RK9Growth.Pivot.growthLower
open RK9Growth in
example : GrowthLowerLiminfClaim := RK9Growth.Up.growthLowerLiminf
open RK9Growth in
example : GrowthUpperClaim := RK9Growth.Up.growthUpper
open RK9Growth in
example : GrowthUpperNatClaim := RK9Growth.Up.growthUpperNat
open RK9Growth in
example : GrowthUpperRationalClaim := RK9Growth.Up.growthUpperRational
open RK9Growth in
example : GrowthUpperAsymClaim := RK9Growth.Up.growthUpperAsym
open RK9Growth in
example : ThetaClaim := RK9Growth.Up.theta
open RK9Growth in
example : ThetaAsymptoticsClaim := RK9Growth.Up.thetaAsymptotics
open RK9Growth in
example : GrowthFullClaim := RK9Growth.Up.growthFull
open RK9Growth in
example : GrowthFullClaimV1 := RK9Growth.Up.growthFullV1
open RK9Growth in
example : OrderStagesNonemptyClaim := RK9Growth.Up.orderStagesNonempty
open RK9Growth in
example : SmallValuesClaim := RK9Growth.Small.smallValues

#print axioms RK9Growth.Pivot.growthLowerFinite
#print axioms RK9Growth.Pivot.growthLowerInt
#print axioms RK9Growth.Pivot.growthLower
#print axioms RK9Growth.Up.growthLowerLiminf
#print axioms RK9Growth.Up.growthUpper
#print axioms RK9Growth.Up.growthUpperNat
#print axioms RK9Growth.Up.growthUpperRational
#print axioms RK9Growth.Up.growthUpperAsym
#print axioms RK9Growth.Up.theta
#print axioms RK9Growth.Up.thetaAsymptotics
#print axioms RK9Growth.Up.growthFull
#print axioms RK9Growth.Up.growthFullV1
#print axioms RK9Growth.Up.orderStagesNonempty
#print axioms RK9Growth.Small.smallValues
