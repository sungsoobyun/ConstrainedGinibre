module

public import ConstrainedGinibre.Stage2.Definitions
public import ConstrainedGinibre.Stage2.Proofs.Expansion
public import ConstrainedGinibre.Stage2.Frozen.CosineCoeffValues
public import ConstrainedGinibre.Stage2.Frozen.CosineCoeffDecay
public import Mathlib.Tactic

/-! Proofs for the Laurent results of Stage 2. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre.Stage2.Proofs.Laurent

local notation "unitAt" => circleMap (0 : ℂ) 1
local notation "kernelAt" => fun (w : ℂ) (v : ℝ) => (w + unitAt v) / (w - unitAt v)
local notation "Hform" => fun (p : MixedWall) (w : ℂ) =>
  (1 / (2 * (Real.pi : ℂ))) * ∫ v in -Real.pi..Real.pi,
    kernelAt w v * (boundaryX p v : ℂ)
local notation "Fform" => fun (p : MixedWall) (w : ℂ) =>
  (p.radius : ℂ) * (w - w⁻¹) + Hform p w
local notation "modeAt" => fun (α : OpenAngle) (n : ℕ) (w : ℂ) =>
  (cosineCoeff α (n+1) : ℂ) / w ^ (n+1)

private theorem coefficient_one (p : MixedWall) :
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

theorem exteriorMap_laurent (p : MixedWall) :
    (fun w : ℂ => Fform p w - ((p.radius : ℂ) * w + (p.constantTerm : ℂ) +
      ((p.radius - p.radius⁻¹ : ℝ) : ℂ) / w +
      ((2 * p.strength * p.radius * Real.sin p.angle ^ 3 / (3 * Real.pi) : ℝ) : ℂ) / w ^ 2))
      =O[cocompact ℂ] (fun w : ℂ => (w ^ 3)⁻¹) := by
  let C := ‖((p.strength*p.radius:ℝ):ℂ)‖ * ∑' n : ℕ, |cosineCoeff p.angle (n+3)|
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨C, ?_⟩
  filter_upwards [tendsto_norm_cocompact_atTop (E := ℂ) (Ioi_mem_atTop (1:ℝ))] with w hw
  have he : w ∈ openExterior := hw
  have hw₀ : w ≠ 0 := by intro h; norm_num [h] at hw
  have hS := Expansion.schwarz_series p ⟨w,he⟩
  have hu := Summable.of_norm ((exteriorSeries_uniform p.angle).1 ⟨w,(show 1 < ‖w‖ from hw).le⟩)
  let tail := fun n : ℕ => (cosineCoeff p.angle (n+3):ℂ) / w^n
  have habs := (summable_nat_add_iff (f := fun n : ℕ => |cosineCoeff p.angle (n+1)|) 2).mpr
    (cosineCoeff_decay p.angle).2
  have ht (n : ℕ) : ‖tail n‖ ≤ |cosineCoeff p.angle (n+3)| := by
    simp only [tail,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact div_le_self (abs_nonneg _) (one_le_pow₀ (show 1 < ‖w‖ from hw).le)
  have hbound := (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun n => norm_nonneg _) ht habs)).trans
    (Summable.tsum_le_tsum ht (Summable.of_nonneg_of_le (fun n => norm_nonneg _) ht habs) habs)
  have hsplit := hu.sum_add_tsum_nat_add 2
  have hshift (n : ℕ) : modeAt p.angle (n+2) w = tail n / w^3 := by
    change (_ : ℂ) / w^(n+3) = _ / _
    rw [pow_add]
    dsimp [tail]
    ring
  change (∑ n ∈ Finset.range 2, modeAt p.angle n w) + (∑' n : ℕ, modeAt p.angle (n+2) w) =
    ∑' n : ℕ, modeAt p.angle n w at hsplit
  simp_rw [hshift] at hsplit
  rw [tsum_div_const] at hsplit
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one] at hsplit
  change exteriorSchwarz p ⟨w,he⟩ = _ at hS
  have hb₁ := congrArg (fun a : ℝ => (a:ℂ)) (coefficient_one p)
  push_cast at hb₁
  have heq : Fform p w - ((p.radius:ℂ)*w + (p.constantTerm:ℂ) +
      ((p.radius-p.radius⁻¹:ℝ):ℂ)/w +
      ((2*p.strength*p.radius*Real.sin p.angle^3/(3*Real.pi):ℝ):ℂ)/w^2) =
      ((p.strength*p.radius:ℝ):ℂ) * (∑' n, tail n) / w^3 := by
    change (p.radius:ℂ)*(w-w⁻¹) + exteriorSchwarz p ⟨w,he⟩ - _ = _
    rw [hS]
    change _ * _ + (_ + _ + _ * (∑' n : ℕ, modeAt p.angle n w)) - _ = _
    rw [← hsplit]
    dsimp only
    rw [(cosineCoeff_values p.angle).2.2.1]
    push_cast
    linear_combination (norm := ring_nf) w⁻¹ * hb₁
  change ‖Fform p w - _‖ ≤ C * ‖(w^3)⁻¹‖
  rw [heq, norm_div, norm_mul, norm_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound (norm_nonneg _)) (by positivity)

end ConstrainedGinibre.Stage2.Proofs.Laurent
end
