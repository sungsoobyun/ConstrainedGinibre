module

public import ConstrainedGinibre.Stage9.Frozen.MixedMomentAngular
public import ConstrainedGinibre.ProofInputs.AnnularProofD
public import ConstrainedGinibre.ProofInputs.RemovalProofD
public import ConstrainedGinibre.ProofInputs.WeakC
public import ConstrainedGinibre.ProofInputs.WeylC

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem mixedMoment_angular
      (q : QParam) :
    let α := Real.arccos (q:ℝ)
    let R := qRadius q
    fullFirstMoment (qWall q) = 2*R/Real.pi*
      (Real.sin α+(Real.pi-α)*Real.cos α-R^2*(Real.sin α)^3/3) ∧
    Real.sin α+(Real.pi-α)*Real.cos α-(Real.sin α)^3/3 =
      (∫ v in α..Real.pi, Real.sin v*(Real.pi-v+Real.sin v*Real.cos v)) ∧
    (2*R/Real.pi)*(∫ v in α..Real.pi, Real.sin v*(Real.pi-v+Real.sin v*Real.cos v))
        ≤ fullFirstMoment (qWall q) ∧
    0 < (2*R/Real.pi)*(∫ v in α..Real.pi, Real.sin v*(Real.pi-v+Real.sin v*Real.cos v)) := by
  exact @ConstrainedGinibre.Conditional.mixedMoment_angular Stage10D.Annulus.annularArgument Stage10C.cauchyDensity Stage10C.dbarWeyl Stage10D.Removal.continuousRemoval q

end ConstrainedGinibre
end
