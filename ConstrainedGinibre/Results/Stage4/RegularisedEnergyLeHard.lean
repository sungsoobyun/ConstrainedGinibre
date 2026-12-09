module

public import ConstrainedGinibre.Stage4.Frozen.RegularisedEnergyLeHard
public import ConstrainedGinibre.ProofInputs.AnnularProofD
public import ConstrainedGinibre.ProofInputs.NewtonC
public import ConstrainedGinibre.ProofInputs.Providers
public import ConstrainedGinibre.ProofInputs.RemovalProofD
public import ConstrainedGinibre.ProofInputs.WeakC
public import ConstrainedGinibre.ProofInputs.WeylC

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem regularised_energy_le_hard
    (p : MixedWall) (ν : ProbabilityMeasure ℂ) :
    quadraticWeightedEnergy 0 (regularisedMeasure p) ≤ hardWallEnergy p.wall (ν : Measure ℂ) := by
  exact @ConstrainedGinibre.Conditional.regularised_energy_le_hard Stage10D.Annulus.annularArgument Stage10C.cauchyDensity Stage10C.dbarWeyl Stage10D.Removal.continuousRemoval Stage10C.newtonianDensity Stage10B.frostman p ν

end ConstrainedGinibre
end
