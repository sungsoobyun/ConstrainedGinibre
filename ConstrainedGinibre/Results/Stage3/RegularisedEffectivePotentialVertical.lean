module

public import ConstrainedGinibre.Stage3.Frozen.RegularisedEffectivePotentialVertical
public import ConstrainedGinibre.ProofInputs.AnnularProofD
public import ConstrainedGinibre.ProofInputs.NewtonC
public import ConstrainedGinibre.ProofInputs.RemovalProofD
public import ConstrainedGinibre.ProofInputs.WeakC
public import ConstrainedGinibre.ProofInputs.WeylC

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem regularisedEffectivePotential_vertical
     (p : MixedWall) (w : openExterior) :
    let z := exteriorMap p w
    fderiv ℝ (regularisedEffectivePotential p) z Complex.I =
      2 * p.radius * (w : ℂ).im * (1 - (‖(w : ℂ)‖ ^ 2)⁻¹) ∧
    (0 < z.im → 0 < fderiv ℝ (regularisedEffectivePotential p) z Complex.I) := by
  exact @ConstrainedGinibre.Conditional.regularisedEffectivePotential_vertical Stage10D.Annulus.annularArgument Stage10C.cauchyDensity Stage10C.dbarWeyl Stage10D.Removal.continuousRemoval Stage10C.newtonianDensity p w

end ConstrainedGinibre
end
