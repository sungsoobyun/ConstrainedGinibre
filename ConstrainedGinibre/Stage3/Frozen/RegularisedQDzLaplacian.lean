module

public import ConstrainedGinibre.Stage3.Proofs.Laplacian

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem regularisedQ_dz_laplacian (t : Ici (0 : ℝ)) (a : ℝ) :
    wirtingerReal (regularisedQ t a) = wallDz t a ∧
    (∀ z : ℂ, z.re ≠ a → DifferentiableAt ℝ (wallDz t a) z ∧
      dbar (wallDz t a) z = (wallLaplacian t a z : ℂ)) ∧
    HasWeakDbarOn (wallDz t a) (fun z => (wallLaplacian t a z : ℂ)) univ ∧
    ∀ᵐ z ∂normalisedArea, wallLaplacian t a z =
      (if a < z.re then 1 else 0) + (if z.re < a then (1 - (regStrength t : ℝ))⁻¹ else 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage3.Proofs.Laplacian.regularisedQ_dz_laplacian t a
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
