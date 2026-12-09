module

public import ConstrainedGinibre.Stage3.Proofs.Basic

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem regularisedQ_formula (t : Ici (0 : ℝ)) (a : ℝ) (z : ℂ) :
    regularisedQ t a z = z.re ^ 2 + z.im ^ 2 +
      (if z.re < a then (t : ℝ) * (a - z.re) ^ 2 else 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage3.Proofs.Basic.regularisedQ_formula t a z
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
