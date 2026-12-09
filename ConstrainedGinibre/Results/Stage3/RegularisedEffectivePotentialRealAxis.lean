module

public import ConstrainedGinibre.Stage3.Frozen.RegularisedEffectivePotentialRealAxis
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

theorem regularisedEffectivePotential_real_axis
     (p : MixedWall) :
    let F := regularisedEffectivePotential p
    (∀ w : openExterior, (w : ℂ).im = 0 →
      fderiv ℝ F (exteriorMap p w) 1 =
        2 * (wallG p (exteriorMap p w).re - p.constantTerm - p.radius * ((w : ℂ).re + (w : ℂ).re⁻¹))) ∧
    (∀ x : ℝ, x < boundaryX p Real.pi → fderiv ℝ F (x : ℂ) 1 < 0) ∧
    (∀ x : ℝ, boundaryX p 0 < x → 0 < fderiv ℝ F (x : ℂ) 1) ∧
    ∀ x : ℝ, regularisedRobin p ≤ F (x : ℂ) := by
  exact @ConstrainedGinibre.Conditional.regularisedEffectivePotential_real_axis Stage10D.Annulus.annularArgument Stage10C.cauchyDensity Stage10C.dbarWeyl Stage10D.Removal.continuousRemoval Stage10C.newtonianDensity p

end ConstrainedGinibre
end
