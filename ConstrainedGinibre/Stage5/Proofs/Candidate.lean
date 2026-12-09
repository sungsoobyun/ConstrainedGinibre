module

public import ConstrainedGinibre.Stage5.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage4.Proofs.FiniteEnergy

/-! Stage 5. Candidate. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage5.Proofs.Candidate

open Stage4.Proofs

theorem finite (q : QParam) : IsFiniteMeasure (explicitHardMeasure q) :=
  sliceLimit_decomposition q ▸ (hardSlice_regular q).2.2.2.2.1

theorem compactSupport (q : QParam) : IsCompact (explicitHardMeasure q).support :=
  sliceLimit_decomposition q ▸ (hardSlice_regular q).2.2.2.2.2.1

theorem supported (q : QParam) : (explicitHardMeasure q).support ⊆ hardHalfPlane (qWall q) :=
  sliceLimit_decomposition q ▸ (hardSlice_regular q).2.2.2.2.2.2

def pos (v : ℂ × ℂ) := (planeLogKernel v.1 v.2).toENNReal
def neg (v : ℂ × ℂ) := (-(planeLogKernel v.1 v.2)).toENNReal
def logReal (v : ℂ × ℂ) := (planeLogKernel v.1 v.2).toReal

theorem pos_cont : Continuous pos := EReal.continuous_toENNReal.comp SignedEnergy.log_cont
theorem neg_cont : Continuous neg := EReal.continuous_toENNReal.comp SignedEnergy.log_cont.neg

theorem log_real_split (v : ℂ × ℂ) : logReal v = (pos v).toReal - (neg v).toReal := by
  unfold logReal pos neg
  generalize planeLogKernel v.1 v.2 = s
  induction s using EReal.rec with
  | bot => simp
  | top => simp
  | coe x =>
    rw [← EReal.coe_neg]
    rcases le_total 0 x with h|h
    · simp [ENNReal.toReal_ofReal h,ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h)]
    · simp [ENNReal.ofReal_of_nonpos h,ENNReal.toReal_ofReal (neg_nonneg.mpr h)]

theorem pos_finite (q : QParam) : (∫⁻ v, pos v ∂(explicitHardMeasure q).prod (explicitHardMeasure q)) < ⊤ := by
  rw [← sliceLimit_decomposition]
  letI := (hardSlice_regular q).2.2.2.2.1
  rw [lintegral_prod _ pos_cont.aemeasurable]
  refine lt_of_le_of_lt (lintegral_mono (g := fun _ => ENNReal.ofReal (8*qRadius q/Real.pi))
    (fun z => FiniteEnergy.fibre_bound q z)) ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem neg_finite (q : QParam) : (∫⁻ v, neg v ∂(explicitHardMeasure q).prod (explicitHardMeasure q)) < ⊤ := by
  letI := finite q
  exact (SignedEnergy.neg_lintegral _ (compactSupport q)).trans_lt ENNReal.ofReal_lt_top

theorem data (q : QParam) :
    (∀ᵐ v ∂(explicitHardMeasure q).prod (explicitHardMeasure q), v.1 ≠ v.2) ∧
    Integrable logReal ((explicitHardMeasure q).prod (explicitHardMeasure q)) := by
  have hp := ae_lt_top pos_cont.measurable (pos_finite q).ne
  have hn := ae_lt_top neg_cont.measurable (neg_finite q).ne
  refine ⟨?_,?_⟩
  · filter_upwards [hp] with v hv
    intro he
    simpa [pos,he,planeLogKernel] using hv
  · simp_rw [show logReal = fun v => (pos v).toReal - (neg v).toReal from funext log_real_split]
    exact ((integrable_toReal_iff pos_cont.aemeasurable (hp.mono fun _ h => h.ne)).mpr (pos_finite q).ne).sub
      ((integrable_toReal_iff neg_cont.aemeasurable (hn.mono fun _ h => h.ne)).mpr (neg_finite q).ne)

theorem inside_energy (a : ℝ) (μ : ProbabilityMeasure ℂ) (hs : (μ : Measure ℂ).support ⊆ hardHalfPlane a)
    (hd : ∀ᵐ v ∂(μ : Measure ℂ).prod μ, v.1 ≠ v.2) (hl : Integrable logReal ((μ : Measure ℂ).prod μ))
    (hq : Integrable (fun z : ℂ => ‖z‖^2) (μ : Measure ℂ)) :
    (hardWallEnergy a (μ : Measure ℂ) : EReal) =
      (((∫ v, logReal v ∂(μ : Measure ℂ).prod μ) + ∫ z, ‖z‖^2 ∂(μ : Measure ℂ) : ℝ) : EReal) := by
  rw [(hardWallEnergy_eq a μ).2,ite_eq_left ((hardWallEnergy_eq a μ).1.mpr hs)]
  simpa [quadraticField,logReal] using quadraticWeightedEnergy_split 0 measurable_const μ hd hl
    (by convert hq using 1; ext z; simp [quadraticField])

theorem moment_integrable (q : QParam) : Integrable (fun z : ℂ => ‖z‖^2) (explicitHardMeasure q) := by
  letI := finite q
  exact SignedEnergy.integrable_compact (by fun_prop) (compactSupport q) Measure.support_mem_ae

end ConstrainedGinibre.Stage5.Proofs.Candidate
end
