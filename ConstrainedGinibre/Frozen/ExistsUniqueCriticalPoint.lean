module

public import ConstrainedGinibre.Proofs.HeightCalculus

/-! Approved stage 1 theorem `existsUnique_criticalPoint`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

local notation "Y" => fun q : QParam =>
  IccExtend (by norm_num : (-1 : ℝ) ≤ 1) (height q)

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem existsUnique_criticalPoint (q : QParam) :
    ∃! m : Ioo (-1 : ℝ) (q : ℝ), deriv (Y q) (m : ℝ) = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Proofs.HeightCalculus.existsUnique_criticalPoint q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
