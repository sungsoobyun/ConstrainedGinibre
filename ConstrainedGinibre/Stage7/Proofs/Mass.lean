module

public import ConstrainedGinibre.Stage7.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage7.Proofs.Integration
public import ConstrainedGinibre.Stage4.Proofs.HardSlices

open ConstrainedGinibre.Conditional

/-! Stage 7. Mass. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre.Stage7.Proofs.Mass

open Stage4.Proofs Real
open scoped Interval
open ConstrainedGinibre.Proofs.Coordinates (qRadius_pos)

theorem bulk_slice_mass (q : QParam) :
    (normalisedArea (hardBulk q)).toReal = (2*qRadius q/Real.pi) * ∫ u in (q:ℝ)..1, hardHeight q u := by
  let φ : BoundedContinuousFunction ℂ ℝ := 1
  have h := HardSlices.slice_integral_on q (s := Ioo (q:ℝ) 1) measurableSet_Ioo
    (fun u hu => ⟨(q.property.1.trans hu.1).le,hu.2.le⟩) φ
  rw [(hardBulk_slice q).2] at h
  have hL : (∫ z, φ z ∂normalisedArea.restrict (hardBulk q)) = (normalisedArea (hardBulk q)).toReal := by
    simp [φ, measureReal_def]
  rw [hL] at h
  have he : (∫ u in Ioo (q:ℝ) 1, verticalIntegral φ (hardSliceX q u) (hardHeight q u)) =
      ∫ u in Ioo (q:ℝ) 1, 2 * hardHeight q u := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    have hy := HardSlices.height_nonneg q ⟨(q.property.1.trans hu.1).le,hu.2.le⟩
    simp [verticalIntegral,φ,Real.volume_real_Ioo_of_le (show -hardHeight q u ≤ hardHeight q u by linarith),
      measureReal_restrict_apply,sub_neg_eq_add,two_mul]
  rw [he, integral_const_mul] at h
  rw [intervalIntegral.integral_of_le q.property.2.le, integral_Ioc_eq_integral_Ioo, h]
  ring

theorem height_integral (q : QParam) :
    (∫ u in (q:ℝ)..1, hardHeight q u) = qRadius q / Real.pi *
      ((2*Real.pi - qAngle q)*((qAngle q : ℝ)-Real.sin (qAngle q)*(q:ℝ))/2 -
       Real.sin (qAngle q)/2*(Real.sin (qAngle q)-(qAngle q:ℝ)*(q:ℝ))) := by
  let α : OpenAngle := ⟨qAngle q,(qAngle_spec q).1⟩
  have ha : Real.cos (α:ℝ) = (q:ℝ) := (qAngle_spec q).2
  have hs := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := (α:ℝ)) (g := hardHeight q)
    (fun x _ => Real.hasDerivAt_cos x) Real.continuous_sin.neg.continuousOn (Levels.height_cont q)
  rw [Real.cos_zero,ha] at hs
  conv_rhs at hs => rw [intervalIntegral.integral_symm]
  have hchange : (∫ u in (q:ℝ)..1, hardHeight q u) = ∫ θ in 0..(α:ℝ), hardHeight q (Real.cos θ)*Real.sin θ := by
    simp only [Function.comp_apply, mul_neg, intervalIntegral.integral_neg, neg_inj] at hs
    exact hs.symm
  have hc := Integration.junction_cont α
  have hi : IntervalIntegrable (fun θ => (2*Real.pi-(α:ℝ)) * Real.sin θ^2) volume 0 (α:ℝ) :=
    (continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun θ => junctionTerm α θ * Real.sin θ) volume 0 (α:ℝ) := (hc.mul Real.continuous_sin).intervalIntegrable (μ := volume) 0 (α:ℝ)
  rw [hchange]
  calc
    _ = ∫ θ in 0..(α:ℝ), qRadius q/Real.pi * ((2*Real.pi-(α:ℝ))*Real.sin θ^2 - junctionTerm α θ * Real.sin θ) := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [uIcc_of_le α.property.1.le] at hθ
      have h := height_cos_eq q ⟨θ,hθ.1,hθ.2.trans α.property.2.le⟩
      dsimp only
      rw [HardSlices.height_cos]
      change height q (cosHeightArg θ) * _ = _
      rw [show height q (cosHeightArg θ) = qRadius q/Real.pi * ((2*Real.pi-(α:ℝ))*Real.sin θ - junctionTerm α θ) from h]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi hj, intervalIntegral.integral_const_mul,
        integral_sin_sq, Integration.junction_integral α,ha]
      simp only [Real.sin_zero,zero_mul,sub_zero]
      dsimp [α]
      ring

theorem bulk_value (q : QParam) :
    (normalisedArea (hardBulk q)).toReal =
      (Real.arccos (q:ℝ) - qWall q * qRadius q * Real.sqrt (1-(q:ℝ)^2)) / Real.pi := by
  rw [bulk_slice_mass,height_integral, ← Real.sin_arccos]
  let R := qRadius q
  let A := (qAngle q : ℝ)
  let s := Real.sin A
  obtain ⟨hw,hi⟩ := hard_parameter_identities q
  change qWall q*R - (q:ℝ) = R^2*s^3/Real.pi at hw
  change (R^2)⁻¹ = 2-(A-(q:ℝ)*s)/Real.pi at hi
  have hR : R ≠ 0 := (qRadius_pos q).ne'
  have he : R^2*(2*Real.pi-A+(q:ℝ)*s) = Real.pi := by
    field_simp [hR,Real.pi_ne_zero] at hi
    linarith only [hi]
  have htr : s^2 + (q:ℝ)^2 = 1 := by simpa only [s,A,(qAngle_spec q).2] using Real.sin_sq_add_cos_sq (qAngle q : ℝ)
  change 2*R/Real.pi * (R/Real.pi * ((2*Real.pi-A)*(A-s*(q:ℝ))/2-s/2*(s-A*(q:ℝ)))) =
    (A-qWall q*R*s)/Real.pi
  field_simp [Real.pi_ne_zero] at hw ⊢
  linear_combination (A-(q:ℝ)*s)*he + s*hw + R^2*s^2*htr

theorem component_masses (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) (q : QParam) :
    let m := (Real.arccos (q : ℝ) - qWall q * qRadius q * Real.sqrt (1 - (q : ℝ)^2)) / Real.pi
    (normalisedArea (hardBulk q) : EReal) = (m : EReal) ∧
      (∫ y : ℝ, wallDensity q y) = 1 - m ∧ (wallPart q univ : EReal) = ((1 - m : ℝ) : EReal) := by
  dsimp only
  let B := normalisedArea (hardBulk q)
  let W := wallPart q univ
  have hμ := sliceLimit_mass ap kernel weyl removal q
  rw [sliceLimit_decomposition] at hμ
  have ht : B + W = 1 := by
    simpa [B,W,explicitHardMeasure] using hμ.measure_univ
  have hB : B ≠ ⊤ := fun h => by simp [h] at ht
  have hW : W ≠ ⊤ := fun h => by simp [h] at ht
  have hr := congrArg ENNReal.toReal ht
  rw [ENNReal.toReal_add hB hW, ENNReal.toReal_one] at hr
  have hbulk := bulk_value q
  change B.toReal = _ at hbulk
  have hwall : (∫ y : ℝ, wallDensity q y) = W.toReal := by
    have hf : Continuous (Complex.mk (qWall q)) := Fubini.continuous_mk (continuous_const (y := qWall q)) continuous_id
    dsimp [W,wallPart]
    rw [Measure.map_apply hf.measurable MeasurableSet.univ,preimage_univ,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (wallDensity_regular q).2.2.2
        (ae_of_all _ (wallDensity_regular q).2.1), ENNReal.toReal_ofReal (integral_nonneg (wallDensity_regular q).2.1)]
  refine ⟨?_, ?_, ?_⟩
  · change (B : EReal) = _
    rw [← EReal.coe_ennreal_toReal hB, hbulk]
  · linarith
  · change (W : EReal) = _
    rw [← EReal.coe_ennreal_toReal hW]
    congr 1
    linarith

end ConstrainedGinibre.Stage7.Proofs.Mass
end
