module

public import ConstrainedGinibre.Stage2.Definitions
public import ConstrainedGinibre.Stage2.Frozen.BoundaryWinding
public import ConstrainedGinibre.Stage2.Proofs.Growth
public import ConstrainedGinibre.Stage2.Proofs.Turn
public import ConstrainedGinibre.Stage2.Frozen.AnalyticSchwarzMap
public import ConstrainedGinibre.Stage2.Frozen.ExteriorMapTrace
public import ConstrainedGinibre.Stage2.Frozen.SchwarzExtension
public import Mathlib.Tactic

/-! Proofs for the Annulus results of Stage 2. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre.Stage2.Proofs.Annulus

local notation "unitAt" => circleMap (0 : ℂ) 1
local notation "kernelAt" => fun (w : ℂ) (v : ℝ) => (w + unitAt v) / (w - unitAt v)
local notation "Hform" => fun (p : MixedWall) (w : ℂ) =>
  (1 / (2 * (Real.pi : ℂ))) * ∫ v in -Real.pi..Real.pi,
    kernelAt w v * (boundaryX p v : ℂ)
local notation "Fform" => fun (p : MixedWall) (w : ℂ) =>
  (p.radius : ℂ) * (w - w⁻¹) + Hform p w

open Turn

private def radial (s t : ℝ) : closedExterior :=
  ⟨circleMap 0 (max 1 s) t,by change 1 ≤ ‖circleMap 0 _ _‖; rw [norm_circleMap_zero,
    abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 1).trans (le_max_left _ _))]; exact le_max_left _ _⟩

private theorem radial_cont : Continuous (fun x : ℝ × ℝ => radial x.1 x.2) := by
  unfold radial circleMap
  fun_prop

private theorem closed_value (p : MixedWall) {w : ℂ} (h : w ∈ openExterior) :
    closedExteriorMap p ⟨w,(show 1 < ‖w‖ from h).le⟩ = Fform p w :=
  ((schwarz_extension p).2.2 ⟨w,h⟩).2

set_option maxHeartbeats 600000 in
theorem exteriorMap_counting_annulus (p : MixedWall) {z : ℂ} (hz : z ∉ frontier (filledRegion p)) :
    ∃ r R : ℝ, 1 < r ∧ r < R ∧
      (∀ w : openExterior, exteriorMap p w = z → r < ‖(w : ℂ)‖ ∧ ‖(w : ℂ)‖ < R) ∧
      AnalyticOnNhd ℂ (fun w => Fform p w - z) {w : ℂ | r ≤ ‖w‖ ∧ ‖w‖ ≤ R} ∧
      HasTurn (fun v => Fform p (circleMap 0 R v) - z) 1 ∧
      (z ∈ interior (filledRegion p) → HasTurn (fun v => Fform p (circleMap 0 r v) - z) 1) ∧
      (z ∉ filledRegion p → HasTurn (fun v => Fform p (circleMap 0 r v) - z) 0) := by
  let f := boundaryPoint p
  have hf : Continuous f := by
    have hX := (boundary_regularity p).1
    have hY := (boundary_regularity p).2.1
    unfold f boundaryPoint
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  have hn (y : ℝ) : f y ≠ z := by
    intro h
    apply hz
    rw [← (boundary_geometry p).2.1]
    exact ⟨Circle.exp y,(Trace.point_exp p y).trans h⟩
  let I := Icc (-Real.pi) (2*Real.pi)
  let G := fun q : ℝ × ℝ => closedExteriorMap p (radial q.1 q.2)
  have hG : Continuous G := (schwarz_extension p).2.1.comp radial_cont
  have h1 (y : ℝ) : G (1,y) = f y := by
    simpa only [G,radial,max_self,unitExteriorPoint,f] using exteriorMap_trace p y
  have hU : ∀ᶠ s in 𝓝 (1:ℝ), ∀ y ∈ I, ‖G (s,y)-f y‖ < ‖f y-z‖ := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro y _
    have ha : Continuous (fun q : ℝ × ℝ => ‖G q-f q.2‖) := (hG.sub (hf.comp continuous_snd)).norm
    have hb : Continuous (fun q : ℝ × ℝ => ‖f q.2-z‖) := ((hf.comp continuous_snd).sub continuous_const).norm
    apply (isOpen_lt ha hb).mem_nhds
    change ‖G (1,y)-f y‖ < _
    rw [h1,sub_self,norm_zero]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (hn y))
  obtain ⟨δ,hδ,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  let r := 1+δ
  have hr : 1 < r := by dsimp [r]; linarith
  have hrad {s : ℝ} (hs : 1 < s) (y : ℝ) : G (s,y) = Fform p (circleMap 0 s y) := by
    have h : circleMap 0 s y ∈ openExterior := by
      change 1 < ‖_‖
      simpa [norm_circleMap_zero,abs_of_pos (by linarith : 0<s)] using hs
    unfold G radial
    simp only [max_eq_right hs.le]
    exact closed_value p h
  have hsmall {s : ℝ} (hs : 1 < s) (hsr : s ≤ r) (y : ℝ) (hy : y ∈ I) :
      ‖Fform p (circleMap 0 s y)-f y‖ < ‖f y-z‖ := by
    rw [← hrad hs]
    apply hball ?_ y hy
    rw [Metric.mem_closedBall,Real.dist_eq,abs_of_pos (sub_pos.mpr hs)]
    dsimp [r] at hsr
    linarith
  obtain ⟨C,hC,hbound⟩ := Growth.bound p
  have hP : 0 < p.radius := angularRadius_pos _ _
  let R := max r ((C+‖z‖)/p.radius)+1
  have hR : r < R := (le_max_left ..).trans_lt (lt_add_one _)
  have hsize : C+‖z‖ < R*p.radius := (div_lt_iff₀ hP).mp ((le_max_right ..).trans_lt (lt_add_one _))
  have hbig {w : ℂ} (hw : w ∈ openExterior) : ‖(Fform p w-z)-(p.radius:ℂ)*w‖ ≤ C+‖z‖ := by
    rw [sub_right_comm]
    exact (norm_sub_le ..).trans (add_le_add (hbound ⟨w,hw⟩) (le_refl ‖z‖))
  have hfA := (analytic_schwarz_map p).2.1
  have circExt (s : ℝ) (hs : 1 < s) (y : ℝ) : circleMap 0 s y ∈ openExterior := by
    change 1 < ‖_‖
    simpa [norm_circleMap_zero,abs_of_pos (by linarith : 0<s)] using hs
  have hcirc (s : ℝ) (hs : 1 < s) : Continuous (fun v => Fform p (circleMap 0 s v)-z) := by
    apply continuous_iff_continuousAt.mpr
    intro v
    apply ContinuousAt.sub _ continuousAt_const
    exact (hfA _ (circExt s hs v)).continuousAt.comp (by fun_prop : ContinuousAt (circleMap 0 s) v)
  have hper (s : ℝ) : Fform p (circleMap 0 s (2*Real.pi))-z = Fform p (circleMap 0 s 0)-z := by
    simp [circleMap]
  refine ⟨r,R,hr,hR,?_,?_,?_,?_,?_⟩
  · intro w he
    have hw : 1 < ‖(w:ℂ)‖ := w.property
    constructor
    · by_contra! hs
      have hy : (w:ℂ).arg ∈ I := ⟨(Complex.neg_pi_lt_arg _).le,by linarith [Complex.arg_le_pi (w:ℂ),Real.pi_pos]⟩
      have HH := hsmall hw hs _ hy
      rw [circleMap_zero_norm_arg] at HH
      change Fform p (w:ℂ) = z at he
      rw [he,norm_sub_rev] at HH
      exact (lt_irrefl _ HH)
    · have H := hbig w.property
      change Fform p (w:ℂ) = z at he
      rw [he,sub_self,zero_sub,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hP] at H
      apply lt_of_mul_lt_mul_left (a := p.radius) _ hP.le
      simpa only [mul_comm R p.radius] using H.trans_lt hsize
  · intro w hw
    exact (hfA w (hr.trans_le hw.1)).sub analyticAt_const
  · apply stable (circle_turn (p.radius*R) (mul_pos hP (zero_lt_one.trans (hr.trans hR))))
      (hcirc R (hr.trans hR)).continuousOn (hper R)
    intro v _
    have h := hbig (circExt R (hr.trans hR) v)
    have hid : circleMap 0 (p.radius*R) v = (p.radius:ℂ)*circleMap 0 R v := by simp [circleMap,mul_assoc]
    rw [norm_circleMap_zero,abs_of_pos (mul_pos hP (zero_lt_one.trans (hr.trans hR))),hid]
    exact h.trans_lt (by simpa only [mul_comm p.radius R] using hsize)
  all_goals
    intro h
    apply stable (f := fun v => f v-z) _ (hcirc r hr).continuousOn (hper r)
    · intro v hv
      change ‖(Fform p (circleMap 0 r v)-z)-(f v-z)‖ < ‖f v-z‖
      rw [sub_sub_sub_cancel_right]
      exact hsmall hr le_rfl _ ⟨(by linarith [Real.pi_pos,hv.1]),hv.2⟩
    · first | exact (boundary_winding p z).1 h | exact (boundary_winding p z).2 h

end ConstrainedGinibre.Stage2.Proofs.Annulus
end
