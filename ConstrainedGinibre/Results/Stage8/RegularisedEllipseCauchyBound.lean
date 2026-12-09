module

public import ConstrainedGinibre.Stage8.Frozen.RegularisedEllipseCauchyBound
public import ConstrainedGinibre.ProofInputs.EllipseProofD

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem regularisedEllipse_cauchy_bound
    (t : Ici (0 : ℝ)) (ht : 0 < (t : ℝ)) (a : ℝ) (z : ℂ)
    (hz : z ∉ closedAxisEllipse (regEllipseCentre t a) (regEllipseXRadius t) (regEllipseYRadius t)) :
    ∃ v : ℂ, HasCauchyValue (regEllipseMeasure t a) z v ∧ ‖v‖ ≤ Real.sqrt (1 + (regStrength t : ℝ)) := by
  exact @ConstrainedGinibre.Conditional.regularisedEllipse_cauchy_bound Stage10D.ellipseCauchy t ht a z hz

end ConstrainedGinibre
end
