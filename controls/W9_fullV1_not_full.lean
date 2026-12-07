import GrowLean.Basic
/-! Wrong on purpose: the projection proof of `fullV1_of_full` run backwards. The 2026-12-05
bundle `GrowthFullClaim` is stronger than `GrowthFullClaimV1`: `GrowthUpperClaim` (real `p^{3/2}`
form) is not the rational-coefficient form. Expected: a type mismatch at the fourth component. -/
open RK9 RK9Lower RK9Growth RK9Growth.Basic
theorem w9 (h : GrowthFullClaimV1) : GrowthFullClaim :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, h.2.2.2⟩
