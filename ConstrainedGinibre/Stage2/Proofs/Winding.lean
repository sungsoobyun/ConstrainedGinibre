module

public import ConstrainedGinibre.Stage2.Definitions
public import ConstrainedGinibre.Stage2.Frozen.BoundaryGeometry
public import ConstrainedGinibre.Stage2.Proofs.Turn
public import Mathlib.Tactic

/-! Proofs for the Winding results of Stage 2. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre.Stage2.Proofs.Winding

local notation "unitAt" => circleMap (0 : ℂ) 1

open Region Turn

private theorem lower_half (p : MixedWall) (t : ℝ) :
    boundaryPoint p (2*Real.pi-t) = star (boundaryPoint p t) := by
  rw [show 2*Real.pi-t = -t+2*Real.pi by ring, (boundary_regularity p).2.2.1, (boundary_regularity p).2.2.2]

private theorem inner_base (p : MixedWall) :
    ∃ z ∈ interior (filledRegion p), HasTurn (fun v => boundaryPoint p v-z) 1 := by
  let m := Real.pi/2
  let a := boundaryX p m
  have hm : m ∈ Ioo 0 Real.pi := ⟨Real.pi_div_two_pos,by dsimp [m]; linarith [Real.pi_pos]⟩
  have hshape := boundary_shape p
  have hr₀ := boundary_regularity p
  have hY := (hshape.2 m hm).1.trans_le (hshape.2 m hm).2
  have hL : left p < a := hshape.1 (Ioo_subset_Icc_self hm) (right_mem_Icc.mpr Real.pi_pos.le) hm.2
  have hR : a < right p := hshape.1 (left_mem_Icc.mpr Real.pi_pos.le) (Ioo_subset_Icc_self hm) hm.1
  refine ⟨(a:ℂ),?_,?_⟩
  · rw [interior_eq]
    change (a ∈ Ioo _ _) ∧ |(a:ℂ).im| < upper p a
    rw [Complex.ofReal_im,abs_zero,upper_at p (Ioo_subset_Icc_self hm)]
    exact ⟨⟨hL,hR⟩,hY⟩
  have hc : Continuous (boundaryPoint p) := by
    unfold boundaryPoint
    simp only [Complex.mk_eq_add_mul_I]
    have h₁ := hr₀.1
    have h₂ := hr₀.2.1
    fun_prop
  have hp : boundaryPoint p (2*Real.pi) = boundaryPoint p 0 := by simpa using hr₀.2.2.1 0
  have hpos {v : ℝ} (hv : v ∈ Icc 0 Real.pi) :
      0 < (boundaryX p v-a)*Real.cos v + boundaryY p v*Real.sin v := by
    rcases hv.1.eq_or_lt with h|h
    · rw [← h,Real.cos_zero,Real.sin_zero,mul_zero,add_zero,mul_one]
      exact sub_pos.mpr hR
    rcases hv.2.eq_or_lt with h'|h'
    · rw [h',Real.cos_pi,Real.sin_pi,mul_zero,add_zero,mul_neg_one]
      exact neg_pos.mpr (sub_neg.mpr hL)
    have h₁ := (hshape.2 v ⟨h,h'⟩).1.trans_le (hshape.2 v ⟨h,h'⟩).2
    have h₂ := Real.sin_pos_of_pos_of_lt_pi h h'
    apply add_pos_of_nonneg_of_pos _ (mul_pos h₁ h₂)
    have hc₀ : Real.cos m = 0 := Real.cos_pi_div_two
    rcases le_total v m with hs|hs
    · exact mul_nonneg (sub_nonneg.mpr (hshape.1.antitoneOn hv (Ioo_subset_Icc_self hm) hs))
        (hc₀ ▸ Real.strictAntiOn_cos.antitoneOn hv (Ioo_subset_Icc_self hm) hs)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hshape.1.antitoneOn (Ioo_subset_Icc_self hm) hv hs))
        (hc₀ ▸ Real.strictAntiOn_cos.antitoneOn (Ioo_subset_Icc_self hm) hv hs)
  apply of_ratio_mem (circle_turn 1 zero_lt_one) (hc.sub continuous_const).continuousOn
    (by simp only [Pi.sub_apply,hp])
  intro v hv
  apply Complex.mem_slitPlane_iff.mpr
  left
  have hn : Complex.normSq (unitAt v) = 1 := by simp [Complex.normSq_eq_norm_sq,norm_circleMap_zero]
  simp only [Pi.sub_apply,Complex.div_re,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    sub_zero,circleMap_zero_re,circleMap_zero_im,one_mul,hn,div_one,boundaryPoint]
  by_cases h : v ≤ Real.pi
  · exact hpos ⟨hv.1,h⟩
  · let t := 2*Real.pi-v
    have ht : t ∈ Icc 0 Real.pi := ⟨sub_nonneg.mpr hv.2,by dsimp [t]; linarith⟩
    have H := lower_half p v
    have hx : boundaryX p t = boundaryX p v := congrArg Complex.re H
    have hy : boundaryY p t = -boundaryY p v := congrArg Complex.im H
    have HH := hpos ht
    rw [hx,hy] at HH
    simpa [t,Real.cos_sub,Real.sin_sub] using HH

theorem boundary_winding (p : MixedWall) (z : ℂ) :
    (z ∈ interior (filledRegion p) → HasTurn (fun v => boundaryPoint p v - z) 1) ∧
    (z ∉ filledRegion p → HasTurn (fun v => boundaryPoint p v - z) 0) := by
  have hc : Continuous (boundaryPoint p) := by
    have h₁ := (boundary_regularity p).1
    have h₂ := (boundary_regularity p).2.1
    unfold boundaryPoint
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  have hp : boundaryPoint p (2*Real.pi) = boundaryPoint p 0 := by simpa using (boundary_regularity p).2.2.1 0
  have hfront (t : ℝ) : boundaryPoint p t ∈ frontier (filledRegion p) := by
    rw [← (boundary_geometry p).2.1]
    exact ⟨Circle.exp t,Trace.point_exp p t⟩
  constructor
  · apply propagate hc.continuousOn hp (interior_connected p) _ (inner_base p) z
    intro w hw t _ h
    have hfr : w ∈ frontier (filledRegion p) := h ▸ hfront t
    exact hfr.2 hw
  · apply propagate hc.continuousOn hp (Geometry.exterior_connected p) _ _ z
    · intro w hw t _ h
      exact hw ((compact_filled p).isClosed.frontier_subset (h ▸ hfront t))
    · obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := J) hc.continuousOn
      let b := max C (max (right p) 0) + 1
      have hb : 0 < b := by dsimp [b]; linarith [le_max_right C (max (right p) 0),le_max_right (right p) 0]
      refine ⟨(b:ℂ), ?_, ?_⟩
      · intro h
        have hr := ((mem_filled p _).mp h).1.2
        change b ≤ right p at hr
        dsimp [b] at hr
        linarith [le_max_right C (max (right p) 0),le_max_left (right p) 0]
      · apply stable (const_turn (-(b:ℂ)) (neg_ne_zero.mpr (by exact_mod_cast hb.ne'))) (hc.sub continuous_const).continuousOn
          (by simp only [Pi.sub_apply,hp])
        intro v hv
        simp only [Pi.sub_apply,sub_neg_eq_add,sub_add_cancel,norm_neg,Complex.norm_real,
          Real.norm_eq_abs,abs_of_pos hb]
        exact (hC v hv).trans_lt (lt_of_le_of_lt (le_max_left ..) (lt_add_one _))

end ConstrainedGinibre.Stage2.Proofs.Winding
end
