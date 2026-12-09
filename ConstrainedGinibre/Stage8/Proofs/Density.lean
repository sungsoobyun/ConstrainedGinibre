module

public import ConstrainedGinibre.Stage8.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage8.Proofs.Area

/-! Stage 8. Density. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre.Stage8.Proofs.Density

open Geometry Area
open Stage5.Proofs Stage5.Proofs.Candidate Stage4.Proofs

def density (t : Time) (a : ℝ) : ℂ → ℝ≥0 :=
  (K t a).indicator (fun _ => Real.toNNReal ((A t * B t)⁻¹))

theorem density_spec (t : Time) (a : ℝ) :
    BoundedCompactDensity (density t a) ∧ densityMeasure (density t a) = regEllipseMeasure t a := by
  have hc := compact (C t a) (axes t).1 (axes t).2.1
  let k := Real.toNNReal ((A t * B t)⁻¹)
  constructor
  · refine ⟨measurable_const.indicator hc.measurableSet,
      HasCompactSupport.intro hc (fun z hz => by simp [density, hz]), k, ?_⟩
    intro z
    by_cases hz : z ∈ K t a <;> simp [density, k, hz]
  · have he : (fun z => ((density t a z : ℝ≥0) : ℝ≥0∞)) = (K t a).indicator (fun _ => (k : ℝ≥0∞)) := by
      funext z
      by_cases hz : z ∈ K t a <;> simp [density,k,hz]
    rw [densityMeasure, he, withDensity_indicator hc.measurableSet, withDensity_const]
    change ENNReal.ofReal ((A t*B t)⁻¹) • _ = _
    rw [(axes t).2.2.2]
    rfl

theorem energy_finite (t : Time) (a : ℝ) :
    quadraticWeightedEnergy (wallPenalty t a) (regEllipseMeasure t a) < ⊤ := by
  let μ := regEllipseMeasure t a
  haveI : IsProbabilityMeasure μ := probability t a
  have hc : IsCompact μ.support := by
    rw [show μ.support = K t a from support t a]
    exact compact _ (axes t).1 (axes t).2.1
  let d := (1-L t)⁻¹
  let c := max 1 d
  have hC : 0 ≤ c := zero_le_one.trans (le_max_left _ _)
  have hd : 0 < d := inv_pos.mpr (sub_pos.mpr (lambda_bounds t).2)
  have hb (z : ℂ) (r : ℝ) (hr : 0 < r) : μ (Metric.ball z r) ≤ ENNReal.ofReal (c*r) := by
    by_cases h : r ≤ 1
    · change (ENNReal.ofReal d • normalisedArea.restrict (K t a)) _ ≤ _
      rw [smul_apply,smul_eq_mul]
      apply (mul_le_mul_of_nonneg_left (Measure.restrict_le_self (μ := normalisedArea) (s := K t a) _) bot_le).trans
      rw [Stage6.Proofs.DiskMeasure.area_ball, ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul hd.le]
      apply ENNReal.ofReal_le_ofReal
      calc
        d*r^2 ≤ d*r := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr h)]) hd.le
        _ ≤ c*r := mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le
    · apply (prob_le_one (μ := μ) (s := Metric.ball z r)).trans
      have hh := (one_le_mul_of_one_le_of_one_le (le_max_left 1 d) (le_of_not_ge h))
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hh
  have hf (z : ℂ) : logPositiveMass μ z ≤ ENNReal.ofReal c := by
    simpa [logPositiveMass] using logarithmic_truncation_error μ c hC hb z 1 zero_lt_one
  have hp : (∫⁻ v, pos v ∂μ.prod μ) < ⊤ := by
    rw [lintegral_prod _ pos_cont.aemeasurable]
    exact (lintegral_mono (g := fun _ => ENNReal.ofReal c) hf).trans_lt (by simp)
  have hn := (SignedEnergy.neg_lintegral μ hc).trans_lt ENNReal.ofReal_lt_top
  have hap := ae_lt_top pos_cont.measurable hp.ne
  have han := ae_lt_top neg_cont.measurable hn.ne
  have hdiag : ∀ᵐ v ∂μ.prod μ, v.1 ≠ v.2 := by
    filter_upwards [hap] with v hv
    intro he
    simpa [pos,he,planeLogKernel] using hv
  have hi : Integrable logReal (μ.prod μ) := by
    simp_rw [show logReal = fun v => (pos v).toReal - (neg v).toReal from funext log_real_split]
    exact ((integrable_toReal_iff pos_cont.aemeasurable (hap.mono fun _ h => h.ne)).mpr hp.ne).sub
      ((integrable_toReal_iff neg_cont.aemeasurable (han.mono fun _ h => h.ne)).mpr hn.ne)
  have hfield := regularisedQ_regular t a
  have he := quadraticWeightedEnergy_split _ hfield.1.measurable (⟨μ,inferInstance⟩ : ProbabilityMeasure ℂ)
    hdiag hi (SignedEnergy.integrable_compact (μ := μ) hfield.2.1.continuous hc Measure.support_mem_ae)
  apply lt_top_iff_ne_top.mpr
  intro h
  change ((quadraticWeightedEnergy _ (regEllipseMeasure t a)) : EReal) = _ at he
  rw [h, EReal.coe_ennreal_top] at he
  exact EReal.coe_ne_top _ he.symm

end ConstrainedGinibre.Stage8.Proofs.Density
end
