module

public import ConstrainedGinibre.Stage8.Proofs.Geometry

/-! Stage 8 v1. regularisedEllipse_geometry. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem regularisedEllipse_geometry (t : Ici (0 : ℝ)) (a : ℝ) :
    let l := (regStrength t : ℝ)
    let A := regEllipseXRadius t
    let B := regEllipseYRadius t
    let c := regEllipseCentre t a
    0 < A ∧ 0 < B ∧ A * B = 1 - l ∧
      closedAxisEllipse c A B =
        {z : ℂ | (1 + l) / (1 - l)^2 * (z.re - c)^2 + z.im^2 / (1 + l) ≤ 1} ∧
      (closedAxisEllipse c A B ⊆ {z : ℂ | z.re ≤ a} ↔ Real.sqrt (1 + l) ≤ a) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage8.Proofs.Geometry.regularisedEllipse_geometry t a
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
