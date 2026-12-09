module

public import ConstrainedGinibre.Stage2.Definitions
public import ConstrainedGinibre.Stage2.Proofs.BoundaryCoefficients
public import ConstrainedGinibre.Stage2.Frozen.CosineCoeffDecay
public import Mathlib.Tactic

/-! Proofs for the CosineSeries results of Stage 2. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre.Stage2.Proofs.CosineSeries

local notation "unitAt" => circleMap (0 : ℂ) 1

private abbrev period := 2 * Real.pi
private instance : Fact (0 < period) := ⟨by dsimp [period]; positivity⟩

private theorem character (n : ℤ) (v : ℝ) :
    AddCircle.fourier n (v : AddCircle period) = unitAt ((n:ℝ)*v) := by
  rw [AddCircle.fourier_coe_apply]
  simp only [circleMap, period, Complex.ofReal_one, one_mul, zero_add, Complex.ofReal_mul,
    Complex.ofReal_intCast, Complex.ofReal_ofNat]
  congr 1
  field_simp

private def clipped (α : OpenAngle) (v : ℝ) := max (Real.cos v - Real.cos α) 0

private def onCircle (α : OpenAngle) : C(AddCircle period,ℂ) where
  toFun z := ((max ((AddCircle.fourier 1 z).re - Real.cos α) 0:ℝ):ℂ)
  continuous_toFun := by fun_prop

private theorem onCircle_coe (α : OpenAngle) (v : ℝ) : onCircle α (v : AddCircle period) = (clipped α v:ℂ) := by
  change ((max ((AddCircle.fourier 1 (v : AddCircle period)).re - _) 0:ℝ):ℂ) = _
  rw [character, circleMap_zero_re]
  simp [clipped]

private theorem coeff (α : OpenAngle) (n : ℤ) :
    AddCircle.fourierCoeff (onCircle α) n = (cosineCoeff α n.natAbs : ℂ) / 2 := by
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ (-Real.pi)]
  rw [show -Real.pi + period = Real.pi by dsimp [period]; ring]
  simp_rw [onCircle_coe, character, smul_eq_mul]
  have hc : Continuous (fun v : ℝ => unitAt (((-n:ℤ):ℝ)*v) * (clipped α v:ℂ)) := by unfold clipped; fun_prop
  rw [Poisson.reflect_integral hc]
  have he (v : ℝ) : unitAt (((-n:ℤ):ℝ)*(-v)) * (clipped α (-v):ℂ) +
      unitAt (((-n:ℤ):ℝ)*v) * (clipped α v:ℂ) =
      ((2 * (clipped α v * Real.cos ((n.natAbs:ℝ)*v)):ℝ):ℂ) := by
    have hneg : clipped α (-v) = clipped α v := by simp [clipped]
    rw [hneg]
    have hh : Real.cos (((-n:ℤ):ℝ)*v) = Real.cos ((n.natAbs:ℝ)*v) := by
      cases n with
      | ofNat k => simp only [Int.cast_neg, neg_mul, Real.cos_neg]; rfl
      | negSucc k => rfl
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, circleMap_zero_re, circleMap_zero_im, mul_neg,
      Real.cos_neg, Real.sin_neg, hh, zero_mul, mul_zero, one_mul] <;> ring
  simp_rw [he]
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
  unfold clipped
  rw [BoundaryCoefficients.positive_mode]
  simp [period, Complex.real_smul, field]

theorem positivePart_cosine_series (α : OpenAngle) (v : ℝ) :
    HasSum (fun n : ℕ => cosineCoeff α (n+1) * Real.cos (((n+1 : ℕ) : ℝ) * v))
      (max (Real.cos v - Real.cos α) 0 - (Real.sin α - α * Real.cos α) / Real.pi) := by
  let f := onCircle α
  have hs : Summable (fun n : ℕ => (cosineCoeff α (n+1):ℂ)/2) := by
    exact (Complex.summable_ofReal.mpr (summable_abs_iff.mp (cosineCoeff_decay α).2)).div_const _
  have hcoeff : Summable (AddCircle.fourierCoeff f) := by
    apply Summable.of_add_one_of_neg_add_one
    · simpa only [f, coeff, ← Nat.cast_add_one, Int.natAbs_natCast] using hs
    · simpa only [f, coeff, Int.natAbs_neg, ← Nat.cast_add_one, Int.natAbs_natCast] using hs
  have H := Complex.hasSum_re (AddCircle.hasSum_fourier_series_apply_of_summable hcoeff (v : AddCircle period))
  have hpair := H.nat_add_neg
  have hval := (cosineCoeff_values α).1
  have hpair' : HasSum (fun n : ℕ => cosineCoeff α n * Real.cos ((n:ℝ)*v))
      (clipped α v + cosineCoeff α 0 / 2) := by
    convert hpair using 1
    · funext n
      simp only [f, coeff, character, smul_eq_mul, Int.natAbs_natCast, Int.natAbs_neg,
        Int.cast_neg, Int.cast_natCast, neg_mul, Complex.mul_re, Complex.div_ofNat_re,
        Complex.ofReal_re, Complex.div_ofNat_im, Complex.ofReal_im, circleMap_zero_re,
        one_mul, Real.cos_neg]
      ring
    · simp [f, onCircle_coe, coeff, character, circleMap, clipped]
  apply (hasSum_nat_add_iff 1 (f := fun n : ℕ => cosineCoeff α n * Real.cos ((n:ℝ)*v))).mpr
  convert hpair' using 1
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, hval, clipped]
  ring

end ConstrainedGinibre.Stage2.Proofs.CosineSeries
end
