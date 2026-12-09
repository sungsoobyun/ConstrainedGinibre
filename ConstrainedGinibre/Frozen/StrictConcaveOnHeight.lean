module

public import ConstrainedGinibre.Proofs.HeightCalculus

/-! Approved stage 1 theorem `strictConcaveOn_height`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

local notation "Y" => fun q : QParam =>
  IccExtend (by norm_num : (-1 : ℝ) ≤ 1) (height q)

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem strictConcaveOn_height (q : QParam) : StrictConcaveOn ℝ (Ioo (-1) (q : ℝ)) (Y q) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Proofs.HeightCalculus.strictConcaveOn_height q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
