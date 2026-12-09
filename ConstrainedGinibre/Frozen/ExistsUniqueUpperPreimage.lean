module

public import ConstrainedGinibre.Proofs.Maximum

/-! Approved stage 1 theorem `existsUnique_upperPreimage`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

local notation "Y" => fun q : QParam =>
  IccExtend (by norm_num : (-1 : ℝ) ≤ 1) (height q)

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem existsUnique_upperPreimage (q : QParam) (y : Icc (contactHeight q) (peakHeight q)) :
    ∃! u : Icc (peakPoint q : ℝ) (q : ℝ), (Y q) (u : ℝ) = y :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Proofs.Maximum.existsUnique_upperPreimage q y
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
