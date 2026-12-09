module

public import ConstrainedGinibre.Stage2.Definitions
public import ConstrainedGinibre.Stage2.Frozen.BoundaryXHasDerivAt
public import ConstrainedGinibre.Stage2.Frozen.RealKernelDerivatives
public import ConstrainedGinibre.Stage2.Frozen.SchwarzRealValue
public import ConstrainedGinibre.Stage2.Frozen.SineSqKernelIntegral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import ConstrainedGinibre.Stage2.Frozen.AnalyticSchwarzMap
public import Mathlib.Tactic

/-! Proofs for the RealDerivative results of Stage 2. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre.Stage2.Proofs.RealDerivative

local notation "unitAt" => circleMap (0 : ℂ) 1
local notation "kernelAt" => fun (w : ℂ) (v : ℝ) => (w + unitAt v) / (w - unitAt v)
local notation "Hform" => fun (p : MixedWall) (w : ℂ) =>
  (1 / (2 * (Real.pi : ℂ))) * ∫ v in -Real.pi..Real.pi,
    kernelAt w v * (boundaryX p v : ℂ)
local notation "Fform" => fun (p : MixedWall) (w : ℂ) =>
  (p.radius : ℂ) * (w - w⁻¹) + Hform p w
local notation "denAt" => fun (x v : ℝ) => x ^ 2 - 2 * x * Real.cos v + 1

private def u (y v : ℝ) := Real.sin v / denAt y v
private def du (y v : ℝ) := (Real.cos v * denAt y v - Real.sin v*(2*y*Real.sin v))/(denAt y v)^2

private theorem du_spec {y : ℝ} (h : 1 < |y|) (v : ℝ) : HasDerivAt (u y) (du y v) v := by
  have hd := (((Real.hasDerivAt_cos v).const_mul (2*y)).const_sub (y^2)).add_const 1
  apply ((Real.hasDerivAt_sin v).div hd (realKernel_derivatives h v).1.ne').congr_deriv
  dsimp [du]
  ring

private theorem du_cont {y : ℝ} (h : 1 < |y|) : Continuous (du y) := by
  unfold du
  fun_prop (disch := intro v; exact pow_ne_zero 2 (realKernel_derivatives h v).1.ne')

private theorem poisson_deriv (p : MixedWall) {x : ℝ} (hx : 1 < |x|) :
    HasDerivAt (fun y : ℝ => ∫ v in (0:ℝ)..Real.pi, (y^2-1)/denAt y v * boundaryX p v)
      (∫ v in (0:ℝ)..Real.pi, -2 * (boundaryX p v * du x v)) x := by
  let F := fun y v : ℝ => (y^2-1)/denAt y v * boundaryX p v
  let D := fun y v : ℝ => -2 * (boundaryX p v * du y v)
  have hxC := (boundary_regularity p).1
  have hF {y : ℝ} (hy : 1 < |y|) : Continuous (F y) := by
    unfold F
    fun_prop (disch := intro v; exact (realKernel_derivatives hy v).1.ne')
  have hU : {y : ℝ | 1 < |y|} ∈ 𝓝 x := (isOpen_lt continuous_const continuous_abs).mem_nhds hx
  obtain ⟨δ,hδ,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  let K := Metric.closedBall x δ ×ˢ Icc 0 Real.pi
  have hk : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hD : ContinuousOn (fun a : ℝ × ℝ => D a.1 a.2) K := by
    unfold D du
    fun_prop (disch := intro a ha; exact pow_ne_zero 2 (realKernel_derivatives (hsub ha.1) a.2).1.ne')
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hD
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (bound := fun _ => C) (Metric.closedBall_mem_nhds x hδ)
    ?_ ((hF hx).intervalIntegrable ..) ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hU] with y hy using (hF hy).aestronglyMeasurable
  · exact (continuous_const.mul (hxC.mul (du_cont hx))).aestronglyMeasurable
  · exact ae_of_all _ (fun v hv y hy => hC (y,v) ⟨hy,by simpa [uIcc_of_le Real.pi_pos.le] using uIoc_subset_uIcc hv⟩)
  · apply ae_of_all
    intro v _ y hy
    have hd := (realKernel_derivatives (hsub hy) v).2
    have hh : DifferentiableAt ℝ (fun t : ℝ => (t^2-1)/denAt t v) y := by
      fun_prop (disch := exact (realKernel_derivatives (hsub hy) v).1.ne')
    apply (hh.hasDerivAt.mul_const (boundaryX p v)).congr_deriv
    rw [hd]
    change -2 * deriv (u y) v * _ = _
    rw [(du_spec (hsub hy) v).deriv]
    dsimp [D]
    ring

private theorem parts (p : MixedWall) {x : ℝ} (hx : 1 < |x|) :
    (∫ v in (0:ℝ)..Real.pi, boundaryX p v * du x v) = p.radius *
      ((∫ v in (0:ℝ)..Real.pi, Real.sin v^2 / denAt x v) -
        p.strength * ∫ v in (p.angle:ℝ)..Real.pi, Real.sin v^2 / denAt x v) := by
  let g := fun v : ℝ => Real.sin v^2/denAt x v
  have hg : Continuous g := by unfold g; fun_prop (disch := intro v; exact (realKernel_derivatives hx v).1.ne')
  have hf := (boundary_regularity p).1
  have hu : Continuous (u x) := continuous_iff_continuousAt.mpr (fun v => (du_spec hx v).continuousAt)
  have hparts {a b c : ℝ} (hab : a ≤ b)
      (hd : ∀ v ∈ Ioo a b, HasDerivAt (boundaryX p) (-c * Real.sin v) v) :
      (∫ v in a..b, boundaryX p v * du x v) =
        boundaryX p b*u x b - boundaryX p a*u x a + c*∫ v in a..b, g v := by
    have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := a) (b := b) (u' := fun v => -c * Real.sin v) hf.continuousOn hu.continuousOn
      (by simpa only [min_eq_left hab, max_eq_right hab] using hd) (fun v _ => du_spec hx v)
      ((continuous_const.mul Real.continuous_sin).intervalIntegrable ..) ((du_cont hx).intervalIntegrable ..)
    rw [H]
    have he (v : ℝ) : -c * Real.sin v * u x v = -c * g v := by dsimp [u,g]; ring
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul]
    ring
  have hα := p.angle.property
  have D := boundaryX_hasDerivAt p
  have h₁ := hparts hα.1.le D.1
  have h₂ := hparts hα.2.le (c := (1-p.strength)*p.radius) (fun v hv => (D.2 v hv).congr_deriv (by ring))
  have hi := hf.mul (du_cont hx)
  have hjoin := intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable (μ := volume) (0:ℝ) (p.angle:ℝ))
    (hi.intervalIntegrable (μ := volume) (p.angle:ℝ) Real.pi)
  have hgj := intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (μ := volume) (0:ℝ) (p.angle:ℝ))
    (hg.intervalIntegrable (μ := volume) (p.angle:ℝ) Real.pi)
  change _ = p.radius * ((∫ v in (0:ℝ)..Real.pi, g v) - _)
  rw [← hgj]
  change (∫ v in (0:ℝ)..Real.pi, (boundaryX p * du x) v) = _
  rw [← hjoin]
  change (∫ v in (0:ℝ)..(p.angle:ℝ), boundaryX p v * du x v) +
    (∫ v in (p.angle:ℝ)..Real.pi, boundaryX p v * du x v) = _
  rw [h₁,h₂]
  simp only [u, Real.sin_pi, Real.sin_zero, zero_div, mul_zero]
  dsimp only [g]
  ring

theorem schwarz_real_deriv (p : MixedWall) {x : ℝ} (hx : 1 < |x|) :
    let d := -(2 * p.radius / Real.pi) *
      ((∫ v in (0 : ℝ)..Real.pi, Real.sin v ^ 2 / denAt x v) -
        p.strength * ∫ v in (p.angle : ℝ)..Real.pi, Real.sin v ^ 2 / denAt x v)
    HasDerivAt (Hform p) (d : ℂ) (x : ℂ) ∧ -(p.radius / x ^ 2) ≤ d ∧ d ≤ 0 := by
  let g := fun v : ℝ => Real.sin v^2 / denAt x v
  let A := ∫ v in (0:ℝ)..Real.pi, g v
  let B := ∫ v in (p.angle:ℝ)..Real.pi, g v
  let d := -(2*p.radius/Real.pi)*(A-p.strength*B)
  have hD := poisson_deriv p hx
  rw [intervalIntegral.integral_const_mul, parts p hx] at hD
  have hh := (hD.const_mul (1/Real.pi)).ofReal_comp
  have hr : HasDerivAt (fun y : ℝ => Hform p (y:ℂ)) (d:ℂ) x := by
    apply (hh.congr_deriv ?_).congr_of_eventuallyEq ?_
    · congr 1
      dsimp only [d,A,B,g]
      ring
    · filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
      exact schwarz_real_value p hy
  have hw : (x:ℂ) ∈ openExterior := by change 1 < ‖(x:ℂ)‖; simpa using hx
  have hc := ((analytic_schwarz_map p).1 (x:ℂ) hw).differentiableAt.hasDerivAt
  refine ⟨hc.congr_deriv (hc.comp_ofReal.unique hr), ?_, ?_⟩
  all_goals
    have hg : Continuous g := by unfold g; fun_prop (disch := intro v; exact (realKernel_derivatives hx v).1.ne')
    have hn (v : ℝ) : 0 ≤ g v := div_nonneg (sq_nonneg _) (realKernel_derivatives hx v).1.le
    have hB : 0 ≤ B := intervalIntegral.integral_nonneg_of_forall p.angle.property.2.le hn
    have hBA : B ≤ A := intervalIntegral.integral_mono_interval p.angle.property.1.le
      p.angle.property.2.le le_rfl (ae_of_all _ hn) (hg.intervalIntegrable ..)
    have hs : 0 ≤ p.strength := (regStrength p.time).property.1
    have hs₁ : p.strength ≤ 1 := (regStrength p.time).property.2
    have hR : 0 < p.radius := angularRadius_pos _ _
    have hA : A = Real.pi/(2*x^2) := sineSq_kernel_integral hx
  · have H := mul_le_mul_of_nonneg_left (sub_le_self A (mul_nonneg hs hB))
      (show 0 ≤ 2*p.radius/Real.pi by positivity)
    change -(p.radius/x^2) ≤ -(2*p.radius/Real.pi)*(A-p.strength*B)
    have he : 2*p.radius/Real.pi * A = p.radius/x^2 := by rw [hA]; field_simp
    linarith only [H,he]
  · change -(2*p.radius/Real.pi)*(A-p.strength*B) ≤ 0
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
      (sub_nonneg.mpr ((mul_le_of_le_one_left hB hs₁).trans hBA))

theorem exteriorMap_real_deriv_ge (p : MixedWall) {x : ℝ} (hx : 1 < |x|) :
    ∃ d : ℝ, HasDerivAt (Fform p) (d : ℂ) (x : ℂ) ∧ p.radius ≤ d := by
  have H := schwarz_real_deriv p hx
  dsimp only at H
  obtain ⟨h,hl,_⟩ := H
  have hx₀ : x ≠ 0 := by rintro rfl; norm_num at hx
  have hz : (x:ℂ) ≠ 0 := by exact_mod_cast hx₀
  let b := -(2*p.radius/Real.pi) * ((∫ v in (0:ℝ)..Real.pi, Real.sin v^2 / denAt x v) -
    p.strength * ∫ v in (p.angle:ℝ)..Real.pi, Real.sin v^2 / denAt x v)
  refine ⟨p.radius*(1+1/x^2)+b, ?_, ?_⟩
  · have H := (((hasDerivAt_id (x:ℂ)).sub ((hasDerivAt_id (x:ℂ)).inv hz)).const_mul (p.radius:ℂ)).add h
    apply H.congr_deriv
    dsimp only [b,id_eq]
    push_cast
    ring
  · change -(p.radius/x^2) ≤ b at hl
    rw [mul_add, mul_one, mul_div_assoc',mul_one]
    linarith only [hl]

end ConstrainedGinibre.Stage2.Proofs.RealDerivative
end
