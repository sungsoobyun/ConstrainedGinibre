module

public import ConstrainedGinibre.Stage3.Frozen.RegularisedCauchyIdentification
public import ConstrainedGinibre.ProofInputs.AnnularProofD
public import ConstrainedGinibre.ProofInputs.RemovalProofD
public import ConstrainedGinibre.ProofInputs.WeakC
public import ConstrainedGinibre.ProofInputs.WeylC

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem regularisedCauchy_identification
      (p : MixedWall) :
    regularisedCauchy p = piecewiseCauchy Stage10D.Annulus.annularArgument p ∧
    (∀ z ∈ filledRegion p, regularisedCauchy p z = wallDz p.time p.wall z) ∧
    ∀ w : openExterior, exteriorMap p w + regularisedCauchy p (exteriorMap p w) =
      (p.constantTerm : ℂ) + (p.radius : ℂ) * ((w : ℂ) + (w : ℂ)⁻¹) := by
  exact @ConstrainedGinibre.Conditional.regularisedCauchy_identification Stage10D.Annulus.annularArgument Stage10C.cauchyDensity Stage10C.dbarWeyl Stage10D.Removal.continuousRemoval p

end ConstrainedGinibre
end
