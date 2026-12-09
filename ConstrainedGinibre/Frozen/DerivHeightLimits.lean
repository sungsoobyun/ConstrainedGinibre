module

public import ConstrainedGinibre.Proofs.HeightCalculus

/-! Approved stage 1 theorem `deriv_height_limits`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

local notation "Y" => fun q : QParam =>
  IccExtend (by norm_num : (-1 : ℝ) ≤ 1) (height q)

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem deriv_height_limits (q : QParam) :
    Tendsto (deriv (Y q)) (𝓝[>] (-1 : ℝ)) atTop ∧
    Tendsto (deriv (Y q)) (𝓝[<] (q : ℝ)) atBot :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Proofs.HeightCalculus.deriv_height_limits q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
