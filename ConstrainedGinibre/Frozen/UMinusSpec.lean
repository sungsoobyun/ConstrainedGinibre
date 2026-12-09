module

public import ConstrainedGinibre.Proofs.Branches

/-! Approved stage 1 theorem `uMinus_spec`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

local notation "Y" => fun q : QParam =>
  IccExtend (by norm_num : (-1 : ℝ) ≤ 1) (height q)

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem uMinus_spec (q : QParam) (y : Icc (0 : ℝ) (peakHeight q))
    (u : Icc (-1 : ℝ) (peakPoint q : ℝ)) :
    (Y q) (u : ℝ) = y ↔ u = uMinus q y :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Proofs.Branches.uMinus_spec q y u
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
