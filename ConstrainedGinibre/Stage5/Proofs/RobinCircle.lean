module

public import ConstrainedGinibre.Stage5.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage5.Proofs.Disk
public import ConstrainedGinibre.Stage3.Proofs.Interfaces
public import ConstrainedGinibre.Stage2.Proofs.Trace
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

open ConstrainedGinibre.Conditional

/-! Stage 5. RobinCircle. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage5.Proofs.RobinCircle

open Metric

theorem boundary_mem (p : MixedWall) (t : ℝ) : boundaryPoint p t ∈ frontier (filledRegion p) := by
  rw [← (boundary_geometry p).2.1]
  exact ⟨Circle.exp t,Stage2.Proofs.Trace.point_exp p t⟩

theorem interior_ae (p : MixedWall) : ∀ᵐ z ∂regularisedMeasure p, z ∈ interior (filledRegion p) := by
  have hd := regularisedMeasure_density_support p
  have hf : normalisedArea (frontier (filledRegion p)) = 0 :=
    measure_mono_null (t := mixedInterfaces p) subset_union_left (mixedInterfaces_cover p).2.2
  have h0 := hd.2.2.2.1 hf
  have hae : ∀ᵐ z ∂regularisedMeasure p, z ∉ frontier (filledRegion p) := by rw [ae_iff]; simpa using h0
  filter_upwards [Measure.support_mem_ae,hae] with z hz hn
  rw [hd.2.2.1] at hz
  exact Classical.byContradiction fun hi => hn ⟨subset_closure hz,hi⟩

def kernel (p : MixedWall) (z u : ℂ) := Disk.scaled p u-u*z

theorem nonzero (ap : AnnularArgumentPrinciple) (p : MixedWall) {z : ℂ} (hz : z ∈ interior (filledRegion p))
    {u : ℂ} (hu : u ∈ closedBall 0 1) : kernel p z u ≠ 0 := by
  by_cases h0 : u = 0
  · subst u; simpa [kernel] using (Stage3.Proofs.Basic.radius_pos p).ne'
  obtain h|h := lt_or_eq_of_le (mem_closedBall_zero_iff.mp hu)
  · obtain ⟨w,hw,he⟩ := Disk.scaled_open p h0 h
    have ho : exteriorMap p w ∉ filledRegion p := (exteriorMap_conformal ap p).1.mapsTo w.property
    rw [kernel,he,← mul_sub]; exact mul_ne_zero h0 (sub_ne_zero.mpr fun e => ho (e ▸ interior_subset hz))
  · let w := u⁻¹
    have hw : ‖w‖ = 1 := by simp [w,norm_inv,h]
    have harg : circleMap 0 1 w.arg = w := by simpa only [hw] using circleMap_zero_norm_arg w
    have he := Disk.scaled_eq p (unitExteriorPoint w.arg)
    rw [exteriorMap_trace] at he
    change Disk.scaled p (circleMap 0 1 w.arg)⁻¹ = (circleMap 0 1 w.arg)⁻¹ * _ at he
    rw [harg,show w⁻¹ = u by simp [w]] at he
    have hb := boundary_mem p w.arg
    rw [kernel,he,← mul_sub]
    exact mul_ne_zero h0 (sub_ne_zero.mpr fun e => hb.2 (e ▸ hz))

theorem log_mean (ap : AnnularArgumentPrinciple) (p : MixedWall) {z : ℂ} (hz : z ∈ interior (filledRegion p)) :
    circularMean (fun t => Real.log ‖boundaryPoint p t-z‖) = Real.log p.radius := by
  let F := fun u : ℂ => Real.log ‖kernel p z u‖
  have hc : ContinuousOn (kernel p z) (closedBall 0 1) :=
    (Disk.scaled_cont p).sub (continuousOn_id.mul continuousOn_const)
  have ha : AnalyticOnNhd ℂ (kernel p z) (ball 0 1) := (Disk.scaled_analytic p).sub (analyticOnNhd_id.mul analyticOnNhd_const)
  have hmean : Real.circleAverage F 0 1 = F 0 := by
    apply InnerProductSpace.HarmonicContOnCl.circleAverage_eq
    simp only [abs_one]
    refine ⟨fun u hu => (ha u hu).harmonicAt_log_norm (nonzero ap p hz (ball_subset_closedBall hu)),?_⟩
    exact (hc.norm.log (fun u hu => norm_ne_zero_iff.mpr (nonzero ap p hz hu))).mono
      (closure_minimal ball_subset_closedBall isClosed_closedBall)
  have hb (t : ℝ) : Real.log ‖boundaryPoint p t-z‖ = F (circleMap 0 1 t)⁻¹ := by
    have he := Disk.scaled_eq p (unitExteriorPoint t)
    rw [exteriorMap_trace] at he
    let w := circleMap (0:ℂ) 1 t
    change Disk.scaled p w⁻¹ = w⁻¹*boundaryPoint p t at he
    change _ = Real.log ‖Disk.scaled p w⁻¹-w⁻¹*z‖
    rw [he,← mul_sub,norm_mul,norm_inv,show ‖w‖=1 by simp [w],inv_one,one_mul]
  simp_rw [hb]
  change Real.circleAverage (fun u => F u⁻¹) 0 1 = _
  rw [Real.circleAverage_zero_one_congr_inv,hmean]
  simp [F,kernel,abs_of_pos (Stage3.Proofs.Basic.radius_pos p)]

end ConstrainedGinibre.Stage5.Proofs.RobinCircle
end
