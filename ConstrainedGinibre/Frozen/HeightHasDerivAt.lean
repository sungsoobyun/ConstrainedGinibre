module

public import ConstrainedGinibre.Proofs.HeightCalculus

/-! Approved stage 1 theorem `height_hasDerivAt`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

local notation "Y" => fun q : QParam =>
  IccExtend (by norm_num : (-1 : ℝ) ≤ 1) (height q)

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem height_hasDerivAt (q : QParam) {u : ℝ}
    (hu : u ∈ Ioo (-1 : ℝ) 1) (hne : u ≠ (q : ℝ)) :
    HasDerivAt (Y q) (qRadius q / Real.pi *
      ((Real.sqrt (1 - (q : ℝ) ^ 2) - (2 * Real.pi - Real.arccos q) * u) /
        Real.sqrt (1 - u ^ 2) -
        Real.log ((1 - q * u + Real.sqrt ((1 - (q : ℝ) ^ 2) * (1 - u ^ 2))) /
          |u - (q : ℝ)|))) u :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Proofs.HeightCalculus.height_hasDerivAt q hu hne
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
