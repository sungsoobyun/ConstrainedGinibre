module

public import ConstrainedGinibre.Proofs.Regularisation

/-! Approved stage 1 theorem `regularised_parameters_tendsto`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem regularised_parameters_tendsto (a : mixedWalls hardStrength) :
    let α := angleAtWall hardStrength a
    let R := angularRadius hardStrength (closedPoint α)
    ∀ U ∈ 𝓝 ((α : ℝ), R), ∀ᶠ t : Ici (0 : ℝ) in atTop,
      ∃ h : (a : ℝ) ∈ mixedWalls (regStrength t),
        let θ := angleAtWall (regStrength t) ⟨(a : ℝ), h⟩
        ((θ : ℝ), angularRadius (regStrength t) (closedPoint θ)) ∈ U :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Proofs.Regularisation.regularised_parameters_tendsto a
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
