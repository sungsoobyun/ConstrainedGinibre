module

public import ConstrainedGinibre.Proofs.Maximum

/-! Approved stage 1 theorem `height_at_peak`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

local notation "Y" => fun q : QParam =>
  IccExtend (by norm_num : (-1 : ℝ) ≤ 1) (height q)

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem height_at_peak (q : QParam) :
    StrictMonoOn (Y q) (Icc (-1) (peakPoint q : ℝ)) ∧
    StrictAntiOn (Y q) (Icc (peakPoint q : ℝ) (q : ℝ)) ∧
    contactHeight q < peakHeight q ∧
    ∀ u ∈ Icc (-1 : ℝ) (q : ℝ), u ≠ (peakPoint q : ℝ) → (Y q) u < peakHeight q :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Proofs.Maximum.height_at_peak q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
