module

public import ConstrainedGinibre.Stage2.Frozen.ExteriorMapConformal
public import ConstrainedGinibre.ProofInputs.AnnularProofD

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

local notation "unitAt" => circleMap (0 : ℂ) 1
local notation "kernelAt" => fun (w : ℂ) (v : ℝ) => (w + unitAt v) / (w - unitAt v)
local notation "Hform" => fun (p : MixedWall) (w : ℂ) =>
  (1 / (2 * (Real.pi : ℂ))) * ∫ v in -Real.pi..Real.pi,
    kernelAt w v * (boundaryX p v : ℂ)
local notation "Fform" => fun (p : MixedWall) (w : ℂ) =>
  (p.radius : ℂ) * (w - w⁻¹) + Hform p w

theorem exteriorMap_conformal  (p : MixedWall) :
    Set.BijOn (Fform p) openExterior (filledRegion p)ᶜ ∧
    AnalyticOnNhd ℂ (Fform p) openExterior ∧
    (∀ w ∈ openExterior, deriv (Fform p) w ≠ 0) ∧
    Tendsto (fun w : ℂ => Fform p w / w) (cocompact ℂ) (𝓝 (p.radius : ℂ)) ∧
    0 < p.radius ∧
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (filledRegion p)ᶜ ∧ MapsTo G (filledRegion p)ᶜ openExterior ∧
      LeftInvOn G (Fform p) openExterior ∧ RightInvOn G (Fform p) (filledRegion p)ᶜ := by
  exact @ConstrainedGinibre.Conditional.exteriorMap_conformal Stage10D.Annulus.annularArgument p

end ConstrainedGinibre
end
