module

public import ConstrainedGinibre.Stage9
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage9B.Proofs.Position
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Stage 9B. Cusp. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre.Stage9B.Proofs.Cusp

open Stage7.Proofs.Geometry Stage7.Proofs.Tangents Slopes Position
open ConstrainedGinibre.Proofs.Coordinates (qRadius_pos)

theorem inverse_exists (q : QParam) :
    ∃ H ∈ Ioo (0:ℝ) (qRadius q*(1-(q:ℝ))), ∃ S > (0:ℝ),
      ∃ w : Ioo (0:ℝ) S ≃o Ioo (0:ℝ) H, ∀ s, drop q (w s) = (s:ℝ) := by
  have hnear := (slope_limit q).eventually_lt_atBot 0
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hnear
  let W := qRadius q*(1-(q:ℝ))
  obtain ⟨H,hH,hB⟩ := exists_between (lt_min (show 0 < b from hb) (width_pos q))
  have hHW := (lt_min_iff.mp hB).2
  have hc : Continuous (drop q) := continuous_const.sub (H_cont q)
  have h0 : drop q 0 = 0 := by simp [drop,H_zero]
  have hm : StrictMonoOn (drop q) (Icc 0 H) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn
    intro h hh
    rw [interior_Icc] at hh
    have hd := ((derivatives q hh.1 (hh.2.trans hHW)).1).const_sub (contactHeight q)
    rw [show deriv (drop q) h = _ from hd.deriv]
    exact neg_pos.mpr (hb' ⟨hh.1,hh.2.trans (lt_min_iff.mp hB).1⟩)
  have hS : 0 < drop q H := h0 ▸ hm (left_mem_Icc.mpr hH.le) (right_mem_Icc.mpr hH.le) hH
  have him := hc.continuousOn.image_Ioo_of_strictMonoOn hH.le hm
  rw [h0] at him
  let f : Ioo (0:ℝ) H → Ioo (0:ℝ) (drop q H) := fun h =>
    ⟨drop q h,him ▸ mem_image_of_mem (drop q) h.property⟩
  have hf : StrictMono f := fun x y h => hm (Ioo_subset_Icc_self x.property) (Ioo_subset_Icc_self y.property) h
  have hsur : Function.Surjective f := by
    intro s
    have hs : (s:ℝ) ∈ drop q '' Ioo 0 H := by rw [him]; exact s.property
    obtain ⟨h,hh,he⟩ := hs
    exact ⟨⟨h,hh⟩,Subtype.ext he⟩
  let e := StrictMono.orderIsoOfSurjective f hf hsur
  exact ⟨H,⟨hH,hHW⟩,drop q H,hS,e.symm,fun s => congrArg Subtype.val (e.apply_symm_apply s)⟩

def ratio (q : QParam) (h : ℝ) := drop q h/(h*logScale h)

theorem ratio_limit (q : QParam) : Tendsto (ratio q) (𝓝[>] 0) (𝓝 (1/Real.pi)) := by
  have hb := (smooth_diff q).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have ha := ((tendsto_const_nhds (x:=(1:ℝ))).add (hb.div_atTop logScale_top)).div_const Real.pi
  rw [add_zero] at ha
  apply ha.congr'
  filter_upwards [Ioo_mem_nhdsGT (width_pos q),logScale_top.eventually_gt_atTop 0] with h hh hl
  rw [ratio,drop_eq q hh.1 hh.2]
  field_simp [hl.ne',hh.1.ne',Real.pi_ne_zero]

theorem inversion_ratio (q : QParam) :
    Tendsto (fun h => h/(Real.pi*drop q h/logScale (drop q h))) (𝓝[>] 0) (𝓝 1) := by
  have hπ : 0 < 1/Real.pi := by positivity
  have ha := ratio_limit q
  have hA := (ha.log hπ.ne').div_atTop logScale_top
  have hB := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp logScale_top
  have hlog := ((tendsto_const_nhds (x:=(1:ℝ))).sub hB).sub hA
  rw [sub_zero,sub_zero] at hlog
  have hc := hlog.div (ha.const_mul Real.pi) (mul_pos Real.pi_pos hπ).ne'
  rw [show 1/(Real.pi*(1/Real.pi))=1 by field_simp] at hc
  apply hc.congr'
  filter_upwards [self_mem_nhdsWithin,logScale_top.eventually_gt_atTop 0, ha.eventually (lt_mem_nhds hπ)] with h hh hl hA'
  have hp : 0<h := hh
  have hd : drop q h = h*logScale h*ratio q h := by unfold ratio; field_simp [hp.ne',hl.ne']
  have he : logScale (drop q h) = logScale h - Real.log (logScale h) - Real.log (ratio q h) := by
    have log_id (t : ℝ) : logScale t = -Real.log t := by simp [logScale,one_div]
    rw [log_id (drop q h),hd,Real.log_mul (mul_pos hp hl).ne' hA'.ne', Real.log_mul hp.ne' hl.ne']
    linarith only [log_id h]
  dsimp only [Function.comp_apply,Pi.div_apply,id_eq]
  rw [he]
  rw [hd]
  field_simp [hp.ne',hl.ne',hA'.ne',Real.pi_ne_zero]

theorem contact_cusp_width (q : QParam) :
    let drop := fun h : ℝ => contactHeight q - (freeBoundaryArc q 1 h).im
    ∃ H ∈ Ioo (0 : ℝ) (qRadius q * (1 - (q : ℝ))), ∃ S > (0 : ℝ),
      ∃ w : Ioo (0 : ℝ) S ≃o Ioo (0 : ℝ) H,
        (∀ s : Ioo (0 : ℝ) S, drop (w s : ℝ) = (s : ℝ)) ∧
        ((fun s : Ioo (0 : ℝ) S => (w s : ℝ)) ~[atBot]
          (fun s => Real.pi * (s : ℝ) / Real.log (1 / (s : ℝ)))) ∧
        ((fun s : Ioo (0 : ℝ) S => (w s : ℝ)) =o[atBot] (fun s => (s : ℝ))) ∧
        ∀ ε > (0 : ℝ),
          Tendsto (fun s : Ioo (0 : ℝ) S => (w s : ℝ) / (s : ℝ)^(1 + ε)) atBot atTop := by
  dsimp only
  obtain ⟨H,hH,S,hS,w,hw⟩ := inverse_exists q
  have coe_zero (b : ℝ) (hb : 0<b) : Tendsto (fun x : Ioo (0:ℝ) b => (x:ℝ)) atBot (𝓝[>] 0) := by
    change map _ _ ≤ _
    rw [map_coe_Ioo_atBot hb]
  have ht := (coe_zero H hH.1).comp w.tendsto_atBot
  let x := fun s : Ioo (0:ℝ) S => (w s : ℝ)
  let y := fun s : Ioo (0:ℝ) S => (s:ℝ)
  have ht' : Tendsto x atBot (𝓝[>] 0) := ht
  have hs' : Tendsto y atBot (𝓝[>] 0) := coe_zero S hS
  have hL := logScale_top.comp hs'
  have hEq (s : Ioo (0:ℝ) S) : drop q (x s) = y s := hw s
  have he := (inversion_ratio q).comp ht'
  have hr : Tendsto (fun s => x s/(Real.pi*y s/logScale (y s))) atBot (𝓝 1) := by
    apply he.congr
    intro s; dsimp only [Function.comp_apply]; rw [hEq]
  refine ⟨H,hH,S,hS,w,?_,?_,?_,?_⟩
  · intro s
    simpa [drop,Stage7.Proofs.Geometry.H,freeBoundaryArc] using hw s
  · apply (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr hr
    filter_upwards [hL.eventually_gt_atTop 0] with s hl
    exact (div_pos (mul_pos Real.pi_pos s.property.1) hl).ne'
  · apply Asymptotics.isLittleO_of_tendsto (fun s hs => (s.property.1.ne' hs).elim)
    have hc := hr.mul ((tendsto_const_nhds (x:=Real.pi)).div_atTop hL)
    rw [mul_zero] at hc
    apply hc.congr'
    filter_upwards [hL.eventually_gt_atTop 0] with s hl
    dsimp only [Function.comp_apply,Pi.div_apply]
    change x s/(Real.pi*y s/logScale (y s))*(Real.pi/logScale (y s)) = x s/y s
    change 0 < logScale (y s) at hl
    have hy : 0 < y s := s.property.1
    field_simp [hl.ne',Real.pi_ne_zero,hy.ne']
  · intro ε hε
    have hz0 := ((tendsto_log_mul_rpow_nhdsGT_zero hε).comp hs').neg
    have hz : Tendsto (fun s => logScale (y s)*(y s)^ε) atBot (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · simpa only [Function.comp_apply,logScale,one_div,Real.log_inv,neg_mul,neg_zero] using! hz0
      · filter_upwards [hL.eventually_gt_atTop 0] with s hl
        exact mul_pos hl (Real.rpow_pos_of_pos s.property.1 ε)
    have hd := tendsto_inv_nhdsGT_zero.comp hz
    have hc := (hr.mul_const Real.pi).pos_mul_atTop (by simpa using Real.pi_pos) hd
    apply hc.congr'
    filter_upwards [hL.eventually_gt_atTop 0] with s hl
    dsimp only [Function.comp_apply]
    change x s/(Real.pi*y s/logScale (y s))*Real.pi*(logScale (y s)*(y s)^ε)⁻¹ =
      x s/(y s)^(1+ε)
    rw [Real.rpow_add s.property.1,Real.rpow_one]
    change 0 < logScale (y s) at hl
    have hy : 0 < y s := s.property.1
    dsimp only [y] at hl ⊢
    field_simp [hl.ne',Real.pi_ne_zero,s.property.1.ne',(Real.rpow_pos_of_pos s.property.1 ε).ne']

end ConstrainedGinibre.Stage9B.Proofs.Cusp
end
