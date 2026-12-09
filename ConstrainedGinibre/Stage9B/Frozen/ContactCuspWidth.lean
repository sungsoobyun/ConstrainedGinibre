module

public import ConstrainedGinibre.Stage9B.Proofs.Cusp

/-! Stage 9B v1. contact_cusp_width. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem contact_cusp_width (q : QParam) :
    let drop := fun h : ℝ => contactHeight q - (freeBoundaryArc q 1 h).im
    ∃ H ∈ Ioo (0 : ℝ) (qRadius q * (1 - (q : ℝ))), ∃ S > (0 : ℝ),
      ∃ w : Ioo (0 : ℝ) S ≃o Ioo (0 : ℝ) H,
        (∀ s : Ioo (0 : ℝ) S, drop (w s : ℝ) = (s : ℝ)) ∧
        ((fun s : Ioo (0 : ℝ) S => (w s : ℝ)) ~[atBot]
          (fun s => Real.pi * (s : ℝ) / Real.log (1 / (s : ℝ)))) ∧
        ((fun s : Ioo (0 : ℝ) S => (w s : ℝ)) =o[atBot] (fun s => (s : ℝ))) ∧
        ∀ ε > (0 : ℝ),
          Tendsto (fun s : Ioo (0 : ℝ) S => (w s : ℝ) / (s : ℝ)^(1 + ε)) atBot atTop :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage9B.Proofs.Cusp.contact_cusp_width q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
