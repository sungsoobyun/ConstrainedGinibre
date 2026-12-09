module

public import ConstrainedGinibre.Proofs.HeightCalculus

/-! Approved stage 1 theorem `height_endpoints_contact`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

local notation "Y" => fun q : QParam =>
  IccExtend (by norm_num : (-1 : ℝ) ≤ 1) (height q)

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem height_endpoints_contact (q : QParam) :
    (Y q) (-1) = 0 ∧ (Y q) (q : ℝ) = contactHeight q ∧ 0 < contactHeight q :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Proofs.HeightCalculus.height_endpoints_contact q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
