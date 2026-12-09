module

public import ConstrainedGinibre.Stage5.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage5.Proofs.Disk
public import ConstrainedGinibre.Stage4.Proofs.Fubini
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-! Stage 5. BoundaryMean. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage5.Proofs.BoundaryMean

open Metric InnerProductSpace

theorem mean_re {g : ℂ → ℂ} (hc : ContinuousOn g (closedBall 0 1)) (ha : AnalyticOnNhd ℂ g (ball 0 1)) :
    Real.circleAverage (fun z => (g z).re) 0 1 = (g 0).re := by
  apply InnerProductSpace.HarmonicContOnCl.circleAverage_eq
  simp only [abs_one]
  exact ⟨fun z hz => (ha z hz).harmonicAt_re, (Complex.continuous_re.comp_continuousOn hc).mono (closure_minimal ball_subset_closedBall isClosed_closedBall)⟩

theorem mean_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    circularMean (fun t => f t-g t) = circularMean f-circularMean g := by
  unfold circularMean
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable ..) (hg.intervalIntegrable ..),mul_sub]

theorem even_square_integral (p : MixedWall) :
    (∫ θ in (0:ℝ)..2*Real.pi,(boundaryX p θ)^2) = 2*∫ θ in (0:ℝ)..Real.pi,(boundaryX p θ)^2 := by
  let f := fun θ => (boundaryX p θ)^2
  have hf : Continuous f := (boundary_regularity p).1.pow 2
  have he (θ : ℝ) : f (2*Real.pi-θ) = f θ := by simp [f,boundaryX,Real.cos_sub]
  have h := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := Real.pi) f (2*Real.pi)
  simp only [he,sub_zero,show 2*Real.pi-Real.pi=Real.pi by ring] at h
  change (∫ θ in (0:ℝ)..2*Real.pi,f θ) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi) (hf.intervalIntegrable ..) (hf.intervalIntegrable ..),← h,two_mul]

theorem boundaryPoint_norm_sq_mean (p : MixedWall) :
    circularMean (fun θ => ‖boundaryPoint p θ‖ ^ 2) =
      (2 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, (boundaryX p θ) ^ 2) -
        p.constantTerm ^ 2 + 2 - 2 * p.radius ^ 2 := by
  let X := boundaryX p
  let Z := boundaryPoint p
  let P := fun w : ℂ => (p.radius:ℂ)^2*w^2+2*(p.radius:ℂ)*(p.constantTerm:ℂ)*w
  let H := fun u : ℂ => (p.constantTerm:ℂ)^2 + 2*(p.radius:ℂ)*Disk.linearTerm p u +
      2*(p.constantTerm:ℂ)*u*Disk.linearTerm p u + u^2*(Disk.linearTerm p u)^2
  have hHc : ContinuousOn H (closedBall 0 1) := by
    exact ((continuousOn_const.add (continuousOn_const.mul (Disk.linear_cont p))).add
      ((continuousOn_const.mul continuousOn_id).mul (Disk.linear_cont p))).add
      ((continuousOn_id.pow 2).mul ((Disk.linear_cont p).pow 2))
  have hHa : AnalyticOnNhd ℂ H (ball 0 1) := by
    intro u hu; dsimp [H]; have := Disk.linear_analytic p u hu; fun_prop
  have hPc : Continuous P := by dsimp [P]; fun_prop
  have hPa : AnalyticOnNhd ℂ P (ball 0 1) := by intro u _; dsimp [P]; fun_prop
  let mode := fun θ => (P (circleMap 0 1 θ)).re
  have hmode : Continuous mode := Complex.continuous_re.comp (hPc.comp (continuous_circleMap ..))
  have hmode0 : circularMean mode = 0 := by
    change Real.circleAverage (fun w => (P w).re) 0 1 = _
    rw [mean_re hPc.continuousOn hPa]; simp [P]
  have hcZ : Continuous Z := Stage4.Proofs.Fubini.continuous_mk (boundary_regularity p).1 (boundary_regularity p).2.1
  have hZ : Continuous (fun θ => ((Z θ)^2).re) := Complex.continuous_re.comp (hcZ.pow 2)
  have hid (θ : ℝ) : ((Z θ)^2).re - mode θ = (H (circleMap 0 1 θ)⁻¹).re := by
    let w := circleMap (0:ℂ) 1 θ
    have hwn : w ≠ 0 := by
      have h : ‖w‖ = 1 := by simp [w]
      exact norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)
    have h := Disk.scaled_eq p (unitExteriorPoint θ)
    rw [exteriorMap_trace] at h
    change (p.radius:ℂ)+(p.constantTerm:ℂ)*w⁻¹+(w⁻¹)^2*Disk.linearTerm p w⁻¹ = w⁻¹*Z θ at h
    have he : Z θ = (p.radius:ℂ)*w+(p.constantTerm:ℂ)+w⁻¹*Disk.linearTerm p w⁻¹ := by
      field_simp [hwn] at h ⊢
      linear_combination -h
    change ((Z θ)^2).re-(P w).re = (H w⁻¹).re
    rw [← Complex.sub_re,he]
    congr 1
    dsimp [P,H]
    field_simp [hwn]; ring
  have hmean : circularMean (fun θ => ((Z θ)^2).re) = p.constantTerm^2+2*p.radius^2-2 := by
    have h := congrArg circularMean (funext hid)
    rw [mean_sub hZ hmode,hmode0,sub_zero] at h
    change _ = Real.circleAverage (fun w : ℂ => (H w⁻¹).re) 0 1 at h
    rw [show (fun w : ℂ => (H w⁻¹).re) = (fun w : ℂ => (H w).re) ∘ Inv.inv from rfl] at h
    change _ = Real.circleAverage (fun w : ℂ => (H w⁻¹).re) 0 1 at h
    have he := Real.circleAverage_zero_one_congr_inv (f := fun w : ℂ => (H w).re)
    rw [he,mean_re hHc hHa] at h
    rw [h]
    simp [H,Complex.mul_re,← Complex.ofReal_pow,Disk.linear_zero]
    field_simp [(Stage3.Proofs.Basic.radius_pos p).ne']; ring
  have hnorm (θ : ℝ) : ‖Z θ‖^2 = 2*(X θ)^2-((Z θ)^2).re := by
    rw [← Complex.normSq_eq_norm_sq]; simp [Z,X,boundaryPoint,Complex.normSq_apply,pow_two,Complex.mul_re]; ring
  change circularMean (fun θ => ‖Z θ‖^2) = _
  simp_rw [hnorm]
  have h2 : Continuous (fun θ => 2 * X θ ^ 2) := continuous_const.mul ((boundary_regularity p).1.pow 2)
  rw [mean_sub h2 hZ,hmean]
  unfold circularMean
  dsimp only [X]
  rw [intervalIntegral.integral_const_mul,even_square_integral p]
  ring

end ConstrainedGinibre.Stage5.Proofs.BoundaryMean
end
