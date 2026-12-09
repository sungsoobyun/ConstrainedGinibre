module

public import ConstrainedGinibre.Stage3.Definitions
public import ConstrainedGinibre.Stage3.Proofs.Directions
public import ConstrainedGinibre.Stage3.Proofs.Slopes
public import Mathlib.Tactic

open ConstrainedGinibre.Conditional

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage3.Proofs.Axis

open Identification Directions Orientation Slopes Potential Stage2.Proofs.Region

theorem line_minimum {f d : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hd : ∀ x, HasDerivAt f (d x) x) (hleft : ∀ x < a, d x ≤ 0)
    (hright : ∀ x > b, 0 ≤ d x) (hmid : ∀ x ∈ Icc a b, f x = c) : ∀ x, c ≤ f x := by
  have hC : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hL : AntitoneOn f (Iic a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic _) hC.continuousOn
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hd x).deriv]
    exact hleft x (by simpa using hx)
  have hR : MonotoneOn f (Ici b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) hC.continuousOn
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hd x).deriv]
    exact hright x (by simpa using hx)
  intro x
  by_cases h : x < a
  · rw [← hmid a ⟨le_rfl,hab⟩]
    exact hL h.le le_rfl h.le
  by_cases k : b < x
  · rw [← hmid b ⟨hab,le_rfl⟩]
    exact hR le_rfl k.le k.le
  exact (hmid x ⟨le_of_not_gt h,le_of_not_gt k⟩).ge

theorem middle_mem (p : MixedWall) {x : ℝ} (hx : x ∈ Icc (left p) (right p)) : (x:ℂ) ∈ filledRegion p := by
  obtain ⟨v,hv⟩ := (xrange_bijective p).surjective ⟨x,hx⟩
  have he : boundaryX p v = x := congrArg Subtype.val hv
  refine ⟨v,v.property,he.symm,?_⟩
  simp only [Complex.ofReal_im,abs_zero]
  rcases v.property.1.eq_or_lt with h | hl
  · rw [← h,(boundary_endpoints_contact p).2.2.1]
  rcases v.property.2.eq_or_lt with h | hr
  · rw [h,(boundary_endpoints_contact p).2.2.2.1]
  exact (((boundary_shape p).2 v ⟨hl,hr⟩).1.trans_le ((boundary_shape p).2 v ⟨hl,hr⟩).2).le

theorem signs (p : MixedWall) {x s : ℝ} (hs : 1 < |s|) (hmap : planeMap p (s:ℂ) = (x:ℂ)) :
    (x < left p → wallG p x - p.constantTerm - p.radius*(s+s⁻¹) < 0) ∧
    (right p < x → 0 < wallG p x - p.constantTerm - p.radius*(s+s⁻¹)) := by
  have H := real_bounds p hs
  rw [hmap,Complex.ofReal_re] at H
  have hR := Basic.radius_pos p
  have hL := (Basic.wallG_boundaryX p Real.pi).2
  have hRt := (Basic.wallG_boundaryX p 0).2
  simp only [Real.cos_pi,Real.cos_zero,mul_neg_one,mul_one] at hL hRt
  have width := width p
  change boundaryX p Real.pi < boundaryX p 0 at width
  unfold left right
  constructor
  · intro hx
    have h : s < -1 := by
      rcases lt_abs.mp hs with h | h
      · linarith [H.1 h,mul_pos hR (sub_pos.mpr h)]
      · linarith
    have hm := wallG_slope p hx.le
    have hi : -1 < s⁻¹ := by
      have hs' : 1 < -s := by linarith
      have hh := inv_lt_one_of_one_lt₀ hs'
      rw [inv_neg] at hh
      linarith
    nlinarith [H.2 h,mul_pos hR (show 0 < s⁻¹-s by linarith)]
  · intro hx
    have h : 1 < s := by
      rcases lt_abs.mp hs with h | h
      · exact h
      · have h' : s < -1 := by linarith
        linarith [H.2 h',mul_neg_of_pos_of_neg hR (show s+1<0 by linarith)]
    have hm := wallG_slope p hx.le
    nlinarith [H.1 h,mul_pos hR (show 0 < s-s⁻¹ by linarith [inv_lt_one_of_one_lt₀ h])]


theorem regularisedEffectivePotential_real_axis (ap : AnnularArgumentPrinciple)
    (kernel : CauchyDensityPrinciple) (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple)
    (newton : NewtonianDensityPrinciple) (p : MixedWall) :
    let F := regularisedEffectivePotential p
    (∀ w : openExterior, (w : ℂ).im = 0 →
      fderiv ℝ F (exteriorMap p w) 1 =
        2 * (wallG p (exteriorMap p w).re - p.constantTerm - p.radius * ((w : ℂ).re + (w : ℂ).re⁻¹))) ∧
    (∀ x : ℝ, x < boundaryX p Real.pi → fderiv ℝ F (x : ℂ) 1 < 0) ∧
    (∀ x : ℝ, boundaryX p 0 < x → 0 < fderiv ℝ F (x : ℂ) 1) ∧
    ∀ x : ℝ, regularisedRobin p ≤ F (x : ℂ) := by
  dsimp only
  let F := regularisedEffectivePotential p
  let d := fun x : ℝ => fderiv ℝ F (x:ℂ) 1
  have hD := horizontal ap kernel weyl removal newton p
  have h (x : ℝ) (hx : x < left p ∨ right p < x) :
      (x < left p → d x < 0) ∧ (right p < x → 0 < d x) := by
    have ho : (x:ℂ) ∉ filledRegion p := by
      intro hi
      have hI := ((mem_filled p _).mp hi).1
      rcases hx with h | h
      · exact h.not_ge hI.1
      · exact h.not_ge hI.2
    obtain ⟨w,hw,_⟩ := (exteriorMap_preimages ap p (x:ℂ)).1 ho
    have hwi : (w:ℂ).im = 0 := (exteriorMap_halfPlane ap p w).1.mp (by rw [hw]; simp)
    have hre : ((w:ℂ).re:ℂ) = w := Complex.ext (by simp) (by simpa using hwi.symm)
    have hnorm : 1 < |(w:ℂ).re| := by
      have hn : 1 < ‖(w:ℂ)‖ := w.property
      rwa [← hre,Complex.norm_real,Real.norm_eq_abs] at hn
    have hsg := signs p hnorm (show planeMap p ((w:ℂ).re:ℂ) = (x:ℂ) by rw [hre]; exact hw)
    have hd := hD w hwi
    rw [hw,Complex.ofReal_re] at hd
    change d x = _ at hd
    exact ⟨fun h => by linarith [hsg.1 h],fun h => by linarith [hsg.2 h]⟩
  have hL (x : ℝ) (hx : x < left p) := (h x (Or.inl hx)).1 hx
  have hR (x : ℝ) (hx : right p < x) := (h x (Or.inr hx)).2 hx
  refine ⟨hD,hL,hR,?_⟩
  refine line_minimum (a := left p) (b := right p) (d := d) (width p).le ?_ (fun x hx => (hL x hx).le) (fun x hx => (hR x hx).le) ?_
  · intro x
    have hf := ((regularisedEffectivePotential_dz newton p).1.differentiable (by norm_num) (x:ℂ)).hasFDerivAt
    exact hf.comp_hasDerivAt x (show HasDerivAt (fun x:ℝ => (x:ℂ)) 1 x from Complex.ofRealCLM.hasDerivAt)
  · intro x hx
    exact regularisedEffectivePotential_on_region ap kernel weyl removal newton p _ (middle_mem p hx)

end ConstrainedGinibre.Stage3.Proofs.Axis
end
