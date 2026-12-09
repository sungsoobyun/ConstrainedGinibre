module

public import ConstrainedGinibre.Stage4.Proofs.Levels

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem wallDensity_endpoints (q : QParam) :
    wallDensity q 0 = qRadius q / Real.pi * ((q : ℝ) + 1) ∧
    (∀ y : ℝ, |y| = contactHeight q →
      wallDensity q y = qRadius q / Real.pi *
        ((q : ℝ) - (uMinus q ⟨contactHeight q, (height_endpoints_contact q).2.2.le,
          (height_at_peak q).2.2.1.le⟩ : ℝ))) ∧
    ∀ y : ℝ, peakHeight q ≤ |y| → wallDensity q y = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage4.Proofs.Levels.wallDensity_endpoints q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
