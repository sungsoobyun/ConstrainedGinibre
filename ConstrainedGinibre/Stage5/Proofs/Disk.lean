module

public import ConstrainedGinibre.Stage5.Definitions
public import Mathlib.Tactic
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.Harmonic.MeanValue

/-! Stage 5. Disk. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage5.Proofs.Disk

open Metric

def tail (p : MixedWall) (u : ℂ) : ℂ :=
  ((p.strength*p.radius : ℝ) : ℂ) * ∑' n : ℕ, (cosineCoeff p.angle (n+2) : ℂ) * u^n

def linearTerm (p : MixedWall) (u : ℂ) : ℂ :=
  ((p.radius - p.radius⁻¹ : ℝ) : ℂ) + u*tail p u

def scaled (p : MixedWall) (u : ℂ) : ℂ :=
  (p.radius : ℂ) + (p.constantTerm : ℂ)*u + u^2*linearTerm p u

theorem coefficient_one (p : MixedWall) :
    -p.radius + (1-p.strength)*p.radius + p.strength*p.radius*cosineCoeff p.angle 1 =
      p.radius - p.radius⁻¹ := by
  have hD := angularDenom_pos (regStrength p.time) (closedPoint p.angle)
  have hR : 0 < p.radius := angularRadius_pos _ _
  have hsq : p.radius^2 * angularDenom (regStrength p.time) (closedPoint p.angle) = Real.pi := by
    change (Real.sqrt (Real.pi / _))^2 * _ = _
    rw [Real.sq_sqrt (div_nonneg Real.pi_pos.le hD.le), div_mul_cancel₀ _ hD.ne']
  change p.radius^2 * (Real.pi*(1+p.strength)-p.strength*p.angle +
    p.strength*Real.sin p.angle*Real.cos p.angle) = Real.pi at hsq
  rw [(cosineCoeff_values p.angle).2.1, Real.sin_two_mul]
  field_simp [hR.ne', Real.pi_ne_zero]
  linear_combination (norm := ring_nf) -hsq

theorem summable_shift (p : MixedWall) : Summable (fun n : ℕ => |cosineCoeff p.angle (n+2)|) :=
  (summable_nat_add_iff 1).mpr (cosineCoeff_decay p.angle).2

theorem terms_le (p : MixedWall) (n : ℕ) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖(cosineCoeff p.angle (n+2) : ℂ) * u^n‖ ≤ |cosineCoeff p.angle (n+2)| := by
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hu)

theorem tail_cont (p : MixedWall) : ContinuousOn (tail p) (closedBall 0 1) :=
  continuousOn_const.mul (continuousOn_tsum (fun n => (by fun_prop : Continuous
    (fun u : ℂ => (cosineCoeff p.angle (n+2) : ℂ)*u^n)).continuousOn) (summable_shift p)
    fun n u hu => terms_le p n (mem_closedBall_zero_iff.mp hu))

theorem tail_analytic (p : MixedWall) : AnalyticOnNhd ℂ (tail p) (ball 0 1) := by
  have hd := Complex.differentiableOn_tsum_of_summable_norm (summable_shift p)
    (fun n => (by fun_prop : Differentiable ℂ (fun u : ℂ => (cosineCoeff p.angle (n+2) : ℂ)*u^n)).differentiableOn)
    (isOpen_ball (x := (0:ℂ)) (ε := 1)) (fun n u hu => terms_le p n (mem_ball_zero_iff.mp hu).le)
  exact ((differentiableOn_const _).mul hd).analyticOnNhd isOpen_ball

theorem linear_cont (p : MixedWall) : ContinuousOn (linearTerm p) (closedBall 0 1) :=
  continuousOn_const.add (continuousOn_id.mul (tail_cont p))
theorem linear_analytic (p : MixedWall) : AnalyticOnNhd ℂ (linearTerm p) (ball 0 1) :=
  analyticOnNhd_const.add (analyticOnNhd_id.mul (tail_analytic p))

theorem scaled_cont (p : MixedWall) : ContinuousOn (scaled p) (closedBall 0 1) :=
  (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).add
    ((continuousOn_id.pow 2).mul (linear_cont p))
theorem scaled_analytic (p : MixedWall) : AnalyticOnNhd ℂ (scaled p) (ball 0 1) :=
  (analyticOnNhd_const.add (analyticOnNhd_const.mul analyticOnNhd_id)).add
    ((analyticOnNhd_id.pow 2).mul (linear_analytic p))

@[simp] theorem scaled_zero (p : MixedWall) : scaled p 0 = p.radius := by simp [scaled]
@[simp] theorem linear_zero (p : MixedWall) : linearTerm p 0 = (p.radius - p.radius⁻¹ : ℝ) := by simp [linearTerm]
theorem tail_zero (p : MixedWall) :
    tail p 0 = ((2*p.strength*p.radius*Real.sin p.angle^3/(3*Real.pi) : ℝ) : ℂ) := by
  simp [tail,zero_pow_eq,(cosineCoeff_values p.angle).2.2.1]
  push_cast; ring

theorem scaled_eq (p : MixedWall) (w : closedExterior) :
    scaled p (w:ℂ)⁻¹ = (w:ℂ)⁻¹ * closedExteriorMap p w := by
  let u := (w:ℂ)⁻¹
  have hw : 1 ≤ ‖(w:ℂ)‖ := w.property
  have hn : (w:ℂ) ≠ 0 := by intro h; norm_num [h] at hw
  have hu : ‖u‖ ≤ 1 := by simpa [u,norm_inv] using inv_le_one_of_one_le₀ hw
  have hs : Summable (fun n : ℕ => (cosineCoeff p.angle (n+1) : ℂ)*u^n) := by
    apply Summable.of_norm_bounded (cosineCoeff_decay p.angle).2
    intro n
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hu)
  have ht : (∑' n : ℕ, (cosineCoeff p.angle (n+1) : ℂ) / (w:ℂ)^(n+1)) =
      u*((cosineCoeff p.angle 1 : ℂ)+u*∑' n : ℕ, (cosineCoeff p.angle (n+2) : ℂ)*u^n) := by
    simp_rw [div_eq_mul_inv,← inv_pow,show (w:ℂ)⁻¹ = u from rfl,pow_succ,
      ← mul_assoc,tsum_mul_right]
    rw [hs.tsum_eq_zero_add]
    simp only [Nat.zero_add,pow_zero,mul_one,pow_succ,← mul_assoc,tsum_mul_right]
    ring
  have hc := congrArg ((↑) : ℝ → ℂ) (coefficient_one p)
  push_cast at hc
  change scaled p u = u*((p.radius : ℂ)*((w:ℂ)-u)+
    ((p.constantTerm : ℂ)+(((1-p.strength)*p.radius : ℝ):ℂ)/(w:ℂ) +
    ((p.strength*p.radius:ℝ):ℂ)*∑' n : ℕ, (cosineCoeff p.angle (n+1):ℂ)/(w:ℂ)^(n+1)))
  rw [ht]
  unfold scaled linearTerm tail
  push_cast
  rw [div_eq_mul_inv,show (w:ℂ)⁻¹ = u from rfl]
  have hi : u*(w:ℂ)=1 := inv_mul_cancel₀ hn
  linear_combination -u^2*hc - (p.radius:ℂ)*hi

theorem scaled_open (p : MixedWall) {u : ℂ} (hu : u ≠ 0) (hu' : ‖u‖ < 1) :
    ∃ w : openExterior, (w:ℂ) = u⁻¹ ∧ scaled p u = u * exteriorMap p w := by
  have hw : 1 < ‖u⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hu)).mpr hu'
  let w : openExterior := ⟨_,hw⟩
  let w' : closedExterior := ⟨_,hw.le⟩
  refine ⟨w,rfl,?_⟩
  have he := scaled_eq p w'
  rw [(schwarz_extension p).2.2 w |>.2] at he
  simpa [w',w] using he

end ConstrainedGinibre.Stage5.Proofs.Disk
end
