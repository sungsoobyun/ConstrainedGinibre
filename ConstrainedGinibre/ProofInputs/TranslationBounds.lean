module
public import ConstrainedGinibre.Stage9.Frozen.FullRateTranslationBounds

@[expose] public noncomputable section
open ConstrainedGinibre ConstrainedGinibre.Stage9.Proofs
open RateFunctions Variations

namespace Stage10B
/-- Stage 9's tangent comparison needs only the four fields identifying the moment. -/
theorem fullRate_translation_bounds_of_moment
    (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) (a h : ℝ) :
    2*h*fullFirstMoment (a+h)-h^2 ≤ fullRate (a+h)-fullRate a ∧
      fullRate (a+h)-fullRate a ≤ 2*h*fullFirstMoment a+h^2 := by
  have upper := tangent a (a+h)
  have lower := tangent (a+h) a
  rw [moment_eq ap kernel weyl removal] at upper lower
  constructor <;> nlinarith only [upper, lower]
end Stage10B
end
