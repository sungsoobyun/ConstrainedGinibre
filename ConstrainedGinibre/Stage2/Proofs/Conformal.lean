module

public import ConstrainedGinibre.Stage2.Definitions
public import ConstrainedGinibre.Stage2.Frozen.ExteriorMapPreimages
public import ConstrainedGinibre.Stage2.Proofs.Growth
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Tactic

open ConstrainedGinibre.Conditional

/-! Proofs for the Conformal results of Stage 2. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre.Stage2.Proofs.Conformal

local notation "unitAt" => circleMap (0 : ℂ) 1
local notation "kernelAt" => fun (w : ℂ) (v : ℝ) => (w + unitAt v) / (w - unitAt v)
local notation "Hform" => fun (p : MixedWall) (w : ℂ) =>
  (1 / (2 * (Real.pi : ℂ))) * ∫ v in -Real.pi..Real.pi,
    kernelAt w v * (boundaryX p v : ℂ)
local notation "Fform" => fun (p : MixedWall) (w : ℂ) =>
  (p.radius : ℂ) * (w - w⁻¹) + Hform p w

theorem exteriorMap_conformal (ap : AnnularArgumentPrinciple) (p : MixedWall) :
    Set.BijOn (Fform p) openExterior (filledRegion p)ᶜ ∧
    AnalyticOnNhd ℂ (Fform p) openExterior ∧
    (∀ w ∈ openExterior, deriv (Fform p) w ≠ 0) ∧
    Tendsto (fun w : ℂ => Fform p w / w) (cocompact ℂ) (𝓝 (p.radius : ℂ)) ∧
    0 < p.radius ∧
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (filledRegion p)ᶜ ∧ MapsTo G (filledRegion p)ᶜ openExterior ∧
      LeftInvOn G (Fform p) openExterior ∧ RightInvOn G (Fform p) (filledRegion p)ᶜ := by
  classical
  let f := Fform p
  have hm : MapsTo f openExterior (filledRegion p)ᶜ := by
    intro w hw h
    exact (exteriorMap_preimages ap p (f w)).2.2 h ⟨w,hw⟩ rfl
  have hi : InjOn f openExterior := by
    intro w hw v hv he
    have H := (exteriorMap_preimages ap p (f v)).1 (hm hv)
    exact congrArg Subtype.val (H.unique (y₁ := ⟨w,hw⟩) (y₂ := ⟨v,hv⟩) he rfl)
  have hs : SurjOn f openExterior (filledRegion p)ᶜ := by
    intro z hz
    obtain ⟨w,hw,_⟩ := (exteriorMap_preimages ap p z).1 hz
    exact ⟨w,w.property,hw⟩
  have ha : AnalyticOnNhd ℂ f openExterior := (analytic_schwarz_map p).2.1
  have hd (w : ℂ) (hw : w ∈ openExterior) : deriv f w ≠ 0 := by
    have ht := (exteriorMap_preimages ap p (f w)).2.1 ⟨w,hw⟩ rfl
    have h := (ha w hw).analyticOrderAt_deriv_add_one
    change analyticOrderAt (fun t => f t-f w) w = 1 at ht
    rw [ht] at h
    have h0 : analyticOrderAt (deriv f) w = 0 := by simpa using h
    exact ((ha w hw).deriv.analyticOrderAt_eq_zero).mp h0
  refine ⟨⟨hm,hi,hs⟩,ha,hd,Growth.ratio p,angularRadius_pos _ _,Function.invFunOn f openExterior,?_,
    hs.mapsTo_invFunOn,hi.leftInvOn_invFunOn,hs.rightInvOn_invFunOn⟩
  intro y hy
  obtain ⟨w,hw,rfl⟩ := hs hy
  apply (analyticAt_comp_iff_of_deriv_ne_zero (ha w hw) (hd w hw)).mp
  apply (analyticAt_id (𝕜 := ℂ) (z := w)).congr
  filter_upwards [Analytic.exterior_open.mem_nhds hw] with x hx
  exact (hi.leftInvOn_invFunOn hx).symm

end ConstrainedGinibre.Stage2.Proofs.Conformal
end
