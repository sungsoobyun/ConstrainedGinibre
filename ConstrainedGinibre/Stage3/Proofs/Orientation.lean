module

public import ConstrainedGinibre.Stage3.Definitions
public import ConstrainedGinibre.Stage3.Proofs.Basic
public import ConstrainedGinibre.Stage2.Proofs.Growth
public import Mathlib.Tactic

open ConstrainedGinibre.Conditional

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage3.Proofs.Orientation

def planeMap (p : MixedWall) (w : ℂ) : ℂ :=
  (p.radius:ℂ)*(w-w⁻¹) + 1/(2*(Real.pi:ℂ)) *
    ∫ v in -Real.pi..Real.pi, (w+circleMap 0 1 v)/(w-circleMap 0 1 v) * (boundaryX p v:ℂ)

theorem map_real (ap : AnnularArgumentPrinciple) (p : MixedWall) {w : ℂ} (hw : w ∈ openExterior) :
    (planeMap p w).im = 0 ↔ w.im = 0 := by
  have ha : planeMap p (star w) = star (planeMap p w) := ((analytic_schwarz_map p).2.2 w hw).2
  have hs : star w ∈ openExterior := by change 1 < ‖star w‖; simpa only [norm_star] using (show 1 < ‖w‖ from hw)
  rw [← Complex.conj_eq_iff_im, ← Complex.conj_eq_iff_im]
  constructor
  · intro h
    exact (exteriorMap_conformal ap p).1.injOn hs hw (ha.trans h)
  · intro h
    exact ha.symm.trans (congrArg (planeMap p) h)

theorem map_upper (ap : AnnularArgumentPrinciple) (p : MixedWall) {w : ℂ} (hw : w ∈ openExterior)
    (hi : 0 < w.im) : 0 < (planeMap p w).im := by
  obtain ⟨C,hC,hg⟩ := Stage2.Proofs.Growth.bound p
  have hr := Basic.radius_pos p
  let T := max 1 (C/(p.radius*w.im))+1
  have ht : 1 ≤ T := (le_max_left ..).trans (le_add_of_nonneg_right zero_le_one)
  have hT : C < T*(p.radius*w.im) := (div_lt_iff₀ (mul_pos hr hi)).mp
    ((le_max_right ..).trans_lt (lt_add_one _))
  let ray (s : ℝ) : ℂ := (s:ℂ)*w
  have hRay {s : ℝ} (h : 1 ≤ s) : ray s ∈ openExterior := by
    change 1 < ‖(s:ℂ)*w‖
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans h)]
    exact (show 1 < ‖w‖ from hw).trans_le (le_mul_of_one_le_left (norm_nonneg _) h)
  have hbound := hg ⟨ray T,hRay ht⟩
  have hIm := (Complex.abs_im_le_norm (planeMap p (ray T) - (p.radius:ℂ)*ray T)).trans hbound
  have hEnd : 0 < (planeMap p (ray T)).im := by
    simp only [ray,Complex.sub_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero] at hIm ⊢
    nlinarith only [(abs_le.mp hIm).1,hT]
  let f := fun s => (planeMap p (ray s)).im
  have hm : ContinuousOn f (Icc 1 T) := by
    have hall : ContinuousOn (planeMap p) openExterior := (analytic_schwarz_map p).2.1.continuousOn
    exact Complex.continuous_im.continuousOn.comp (hall.comp (by unfold ray; fun_prop) (fun s hs => hRay hs.1)) (mapsTo_univ _ _)
  by_contra! hn
  have h1 : f 1 ≤ 0 := by simpa [f,ray] using hn
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc ht hm (show (0:ℝ) ∈ Icc (f 1) (f T) from ⟨h1,hEnd.le⟩)
  have hzero := (map_real ap p (hRay hs.1)).mp he
  have hp : 0 < s * w.im := mul_pos (lt_of_lt_of_le zero_lt_one hs.1) hi
  exact (show 0 < (ray s).im by simpa [ray,Complex.mul_im] using hp).ne' hzero


theorem exteriorMap_halfPlane (ap : AnnularArgumentPrinciple) (p : MixedWall) (w : openExterior) :
    ((exteriorMap p w).im = 0 ↔ (w : ℂ).im = 0) ∧ ((exteriorMap p w).im > 0 ↔ (w : ℂ).im > 0) := by
  refine ⟨map_real ap p w.property, ⟨?_,map_upper ap p w.property⟩⟩
  intro hz
  rcases lt_trichotomy (w:ℂ).im 0 with h | h | h
  · have hs : star (w:ℂ) ∈ openExterior := by change 1 < ‖star (w:ℂ)‖; simpa only [norm_star] using (show 1 < ‖(w:ℂ)‖ from w.property)
    have hi : 0 < (star (w:ℂ)).im := by simpa using h
    have H := map_upper ap p hs hi
    rw [show planeMap p (star (w:ℂ)) = star (exteriorMap p w) from ((analytic_schwarz_map p).2.2 _ w.property).2] at H
    simp at H
    linarith
  · have H := (map_real ap p w.property).mpr h
    exact False.elim (hz.ne' H)
  · exact h

end ConstrainedGinibre.Stage3.Proofs.Orientation
end
