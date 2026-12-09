module

public import ConstrainedGinibre.Stage9.Frozen.FullRateTranslationBounds
public import ConstrainedGinibre.ProofInputs.AnnularProofD
public import ConstrainedGinibre.ProofInputs.RemovalProofD
public import ConstrainedGinibre.ProofInputs.TranslationBounds
public import ConstrainedGinibre.ProofInputs.WeakC
public import ConstrainedGinibre.ProofInputs.WeylC

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem fullRate_translation_bounds
     (a h : ℝ) :
    2*h*fullFirstMoment (a+h)-h^2 ≤ fullRate (a+h)-fullRate a ∧
      fullRate (a+h)-fullRate a ≤ 2*h*fullFirstMoment a+h^2 := by
  exact @Stage10B.fullRate_translation_bounds_of_moment Stage10D.Annulus.annularArgument Stage10C.cauchyDensity Stage10C.dbarWeyl Stage10D.Removal.continuousRemoval a h

end ConstrainedGinibre
end
