module

public import ConstrainedGinibre.Stage2.Proofs.Series

/-! Stage 2 v1. exteriorSeries_uniform. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

local notation "modeAt" => fun (α : OpenAngle) (n : ℕ) (w : ℂ) =>
  (cosineCoeff α (n+1) : ℂ) / w ^ (n+1)

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem exteriorSeries_uniform (α : OpenAngle) :
    (∀ w : closedExterior, Summable (fun n : ℕ => ‖modeAt α n (w : ℂ)‖)) ∧
    TendstoUniformlyOn (fun (N : ℕ) (w : ℂ) => ∑ n ∈ Finset.range N, modeAt α n w)
      (fun w : ℂ => ∑' n : ℕ, modeAt α n w) atTop closedExterior :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage2.Proofs.Series.exteriorSeries_uniform α
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
