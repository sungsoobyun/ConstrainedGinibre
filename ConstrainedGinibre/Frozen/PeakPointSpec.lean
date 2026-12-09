module

public import ConstrainedGinibre.Proofs.Maximum

/-! Approved stage 1 theorem `peakPoint_spec`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

local notation "Y" => fun q : QParam =>
  IccExtend (by norm_num : (-1 : ℝ) ≤ 1) (height q)

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem peakPoint_spec (q : QParam) (m : Ioo (-1 : ℝ) (q : ℝ)) :
    deriv (Y q) (m : ℝ) = 0 ↔ m = peakPoint q :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Proofs.Maximum.peakPoint_spec q m
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
