module

public import ConstrainedGinibre.Stage3.Frozen.RegularisedEffectivePotentialDz
public import ConstrainedGinibre.ProofInputs.NewtonC

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem regularisedEffectivePotential_dz  (p : MixedWall) :
    ContDiff ℝ 1 (regularisedEffectivePotential p) ∧
    ∀ z : ℂ, wirtingerReal (regularisedEffectivePotential p) z = wallDz p.time p.wall z - regularisedCauchy p z := by
  exact @ConstrainedGinibre.Conditional.regularisedEffectivePotential_dz Stage10C.newtonianDensity p

end ConstrainedGinibre
end
