import GrowLean.Up.Lift
import GrowLean.Pivot

/-!
# The full growth claim (glup)

`GrowthFullClaim`: the lower bounds proved in `GrowLean.Pivot` and the upper bounds proved in
`GrowLean.Up.Lift`. The other forms follow from the links in `GrowLean.Basic` and `GrowLean.Pivot`.
-/

namespace RK9Growth.Up

open RK9 RK9Lower

theorem growthFull : GrowthFullClaim :=
  ⟨Pivot.growthLowerFinite, Pivot.growthLowerInt, Pivot.growthLower, growthUpperRational,
    growthUpperAsym⟩

theorem growthFullV1 : GrowthFullClaimV1 := Basic.fullV1_of_full growthFull

theorem growthUpperNat : GrowthUpperNatClaim := Basic.upper_iff_upperNat.1 growthUpper

theorem theta : ThetaClaim := Basic.theta_of_full growthFull

theorem thetaAsymptotics : ThetaAsymptoticsClaim := Basic.thetaAsymptotics_of_theta theta

theorem growthLowerLiminf : GrowthLowerLiminfClaim := Pivot.growthLowerLiminf_of_upper growthUpper

theorem orderStagesNonempty : OrderStagesNonemptyClaim := Basic.nonempty_of_upper growthUpper

end RK9Growth.Up
