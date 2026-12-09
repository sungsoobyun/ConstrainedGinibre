module

public import ConstrainedGinibre.Stage8.Frozen.RegularisedEquilibriumEllipse
public import ConstrainedGinibre.ProofInputs.EllipseProofD
public import ConstrainedGinibre.ProofInputs.NewtonC
public import ConstrainedGinibre.ProofInputs.Providers

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem regularisedEquilibrium_ellipse
    (t : Ici (0 : ℝ)) (a : ℝ) (ha : Real.sqrt (1 + (regStrength t : ℝ)) ≤ a) :
    IsProbabilityMeasure (regEllipseMeasure t a) ∧
      (regEllipseMeasure t a).support =
        closedAxisEllipse (regEllipseCentre t a) (regEllipseXRadius t) (regEllipseYRadius t) ∧
      ∀ μ : Measure ℂ, IsQuadraticEquilibrium (wallPenalty t a) μ ↔ μ = regEllipseMeasure t a := by
  exact @ConstrainedGinibre.Conditional.regularisedEquilibrium_ellipse Stage10D.ellipseCauchy Stage10C.newtonianDensity Stage10B.frostman t a ha

end ConstrainedGinibre
end
