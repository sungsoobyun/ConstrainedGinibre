module

public import ConstrainedGinibre.Stage8.Frozen.RegularisedEllipseEulerLagrange
public import ConstrainedGinibre.ProofInputs.EllipseProofD
public import ConstrainedGinibre.ProofInputs.NewtonC

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem regularisedEllipse_eulerLagrange
     (t : Ici (0 : ℝ)) (ht : 0 < (t : ℝ))
    (a : ℝ) (ha : Real.sqrt (1 + (regStrength t : ℝ)) ≤ a) :
    ∃ (u : ℂ → ℝ) (k : ℝ), Continuous u ∧
      (∀ z, HasLogPotentialValue (regEllipseMeasure t a) z (u z : EReal)) ∧
      (∀ z ∈ closedAxisEllipse (regEllipseCentre t a) (regEllipseXRadius t) (regEllipseYRadius t),
        2 * u z + quadraticField (wallPenalty t a) z = k) ∧
      ∀ z, k ≤ 2 * u z + quadraticField (wallPenalty t a) z := by
  exact @ConstrainedGinibre.Conditional.regularisedEllipse_eulerLagrange Stage10D.ellipseCauchy Stage10C.newtonianDensity t ht a ha

end ConstrainedGinibre
end
