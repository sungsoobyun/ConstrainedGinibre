module

public import ConstrainedGinibre.Proofs.HeightCalculus

/-! Approved stage 1 theorem `height_hasDerivAt_deriv_neg`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

local notation "Y" => fun q : QParam =>
  IccExtend (by norm_num : (-1 : ℝ) ≤ 1) (height q)

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem height_hasDerivAt_deriv_neg (q : QParam) {u : ℝ} (hu : u ∈ Ioo (-1) (q : ℝ)) :
    let d := qRadius q / Real.pi *
      ((u * Real.sqrt (1 - (q : ℝ) ^ 2) - (2 * Real.pi - Real.arccos q)) /
        (1 - u ^ 2) ^ (3 / 2 : ℝ) +
        Real.sqrt (1 - (q : ℝ) ^ 2) / ((u - q) * Real.sqrt (1 - u ^ 2)))
    HasDerivAt (deriv (Y q)) d u ∧ d < 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Proofs.HeightCalculus.height_hasDerivAt_deriv_neg q hu
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
