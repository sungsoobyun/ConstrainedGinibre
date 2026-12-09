module

public import ConstrainedGinibre.Stage3.Definitions
public import ConstrainedGinibre.Stage3.Proofs.Trace
public import Mathlib.Tactic

open ConstrainedGinibre.Conditional

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage3.Proofs.Gluing

open Trace Basic

theorem outside_value (ap : AnnularArgumentPrinciple) (p : MixedWall) (w : openExterior) :
    piecewiseCauchy ap p (exteriorMap p w) = exteriorCauchyValue p w (exteriorMap p w) := by
  have ho : exteriorMap p w ∉ filledRegion p := (exteriorMap_conformal ap p).1.mapsTo w.property
  simp only [piecewiseCauchy, dif_neg ho]
  rw [← (mixedExteriorInverse_spec ap p ⟨_,ho⟩ w).mp rfl]

theorem on_closed_map (ap : AnnularArgumentPrinciple) (p : MixedWall) (w : closedExterior) :
    piecewiseCauchy ap p (closedExteriorMap p w) = exteriorCauchyValue p w (closedExteriorMap p w) := by
  rcases (show 1 ≤ ‖(w:ℂ)‖ from w.property).eq_or_lt with h | h
  · let v := (w:ℂ).arg
    have hw : w = unitExteriorPoint v := Subtype.ext (by
      change (w:ℂ) = circleMap 0 1 (w:ℂ).arg
      rw [h, circleMap_zero_norm_arg])
    rw [hw, exteriorMap_trace]
    have hb : boundaryPoint p v ∈ frontier (filledRegion p) := by
      rw [← (boundary_geometry p).2.1]
      exact ⟨⟨w,mem_sphere_zero_iff_norm.mpr h.symm⟩, rfl⟩
    rw [piecewiseCauchy, dif_pos ((boundary_geometry p).2.2.1.isClosed.frontier_subset hb)]
    exact (boundary_match p v).symm
  · let u : openExterior := ⟨w,h⟩
    rw [show closedExteriorMap p w = exteriorMap p u from ((schwarz_extension p).2.2 u).2]
    exact outside_value ap p u

theorem inverse_nonzero (w : closedExterior) : (w : ℂ) ≠ 0 := by
  have hw : 1 ≤ ‖(w:ℂ)‖ := w.property
  intro h
  norm_num [h] at hw


theorem piecewiseCauchy_regular (ap : AnnularArgumentPrinciple) (p : MixedWall) :
    Continuous (piecewiseCauchy ap p) ∧ AnalyticOnNhd ℂ (piecewiseCauchy ap p) (filledRegion p)ᶜ ∧
    (∀ z ∈ filledRegion p, piecewiseCauchy ap p z = wallDz p.time p.wall z) ∧
    ∀ w : openExterior, piecewiseCauchy ap p (exteriorMap p w) = exteriorCauchyValue p w (exteriorMap p w) := by
  have hs := (boundary_geometry p).2.2.1.isClosed
  have hi (z : ℂ) (hz : z ∈ filledRegion p) : piecewiseCauchy ap p z = wallDz p.time p.wall z := by
    simp [piecewiseCauchy, hz]
  refine ⟨?_, ?_, hi, outside_value ap p⟩
  · have h1 := (continuous_wall p).continuousOn.congr hi
    obtain ⟨e,he⟩ := closedExteriorMap_homeomorph ap p
    let S := (interior (filledRegion p))ᶜ
    have h2 : ContinuousOn (piecewiseCauchy ap p) S := by
      rw [continuousOn_iff_continuous_restrict]
      have hc : Continuous (fun z : ↥S => (e.symm z : ℂ)) := continuous_subtype_val.comp e.symm.continuous
      have hv : Continuous (fun z : ↥S => exteriorCauchyValue p (e.symm z) z) := by
        unfold exteriorCauchyValue
        exact (continuous_const.add (continuous_const.mul (hc.add (hc.inv₀ (fun z => inverse_nonzero _))))).sub continuous_subtype_val
      apply hv.congr
      intro z
      have hz : closedExteriorMap p (e.symm z) = (z:ℂ) := by rw [← he, e.apply_symm_apply]
      simpa [hz] using (on_closed_map ap p (e.symm z)).symm
    have hu := h1.union_of_isClosed h2 hs isOpen_interior.isClosed_compl
    have he : filledRegion p ∪ S = univ := by ext z; simp [S]; exact or_iff_not_imp_left.mpr (fun h hi => h (interior_subset hi))
    rwa [he, continuousOn_univ] at hu
  · obtain ⟨G,hG,hm,_,hr⟩ := (exteriorMap_conformal ap p).2.2.2.2.2
    intro z hz
    have hn : G z ≠ 0 := by
      have h := hm hz
      change 1 < ‖G z‖ at h
      rintro he
      norm_num [he] at h
    have H : AnalyticAt ℂ (fun x => exteriorCauchyValue p (G x) x) z :=
      ((analyticAt_const.add (analyticAt_const.mul ((hG z hz).add ((hG z hz).inv hn)))).sub analyticAt_id)
    apply H.congr
    filter_upwards [hs.isOpen_compl.mem_nhds hz] with x hx
    let w : openExterior := ⟨G x,hm hx⟩
    have he : exteriorMap p w = x := hr hx
    simpa [he,w] using (outside_value ap p w).symm

end ConstrainedGinibre.Stage3.Proofs.Gluing
end
