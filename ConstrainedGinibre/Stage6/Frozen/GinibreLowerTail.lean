module

public import ConstrainedGinibre.Stage6.Proofs.LowerTail

/-! Stage 6 v2. ginibre_lowerTail. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.ginibre_lowerTail (law : GinibreEigenvalueLawPrinciple) (wz : GaussianWZPrinciple)
    (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple) (weyl : DbarWeylPrinciple)
    (removal : ContinuousRemovalPrinciple) (newton : NewtonianDensityPrinciple)
    (frostman : QuadraticFrostmanPrinciple) (uniq : ClosedGaussianUniquenessPrinciple)
    (a : ℝ) (ha : a ∈ Ioo (-1 : ℝ) (Real.sqrt 2)) :
    ∃ q : QParam, qWall q = a ∧
      Tendsto (fun N => scaledLog N (ginibreEigenvalueLaw N (allIn N (hardHalfPlane a))))
        atTop (𝓝 (-mixedRate q)) ∧
      Tendsto (fun N => scaledLog N (ginibreMatrixLaw N (matrixHalfPlane N a)))
        atTop (𝓝 (-mixedRate q)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage6.Proofs.LowerTail.ginibre_lowerTail law wz ap kernel weyl removal newton frostman uniq a ha
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
