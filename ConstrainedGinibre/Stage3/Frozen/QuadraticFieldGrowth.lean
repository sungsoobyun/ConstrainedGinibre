module

public import ConstrainedGinibre.Stage3.Proofs.Basic

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem quadraticField_growth (V : ℂ → ℝ≥0) :
    Tendsto (fun z => quadraticField V z - 2 * Real.log ‖z‖) (cocompact ℂ) atTop :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage3.Proofs.Basic.quadraticField_growth V
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
