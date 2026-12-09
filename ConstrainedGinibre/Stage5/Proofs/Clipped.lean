module

public import ConstrainedGinibre.Stage5.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage5.Proofs.Truncation
public import ConstrainedGinibre.Stage4.Proofs.SignedEnergy

/-! Stage 5. Clipped. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage5.Proofs.Clipped

def clip (r : ℝ) (v : ℂ × ℂ) : ℝ := -Real.log (max r ‖v.1-v.2‖)

theorem clip_cont {r : ℝ} (hr : 0 < r) : Continuous (clip r) :=
  ((continuous_const.max (continuous_fst.sub continuous_snd).norm).log
    (fun _ => (hr.trans_le (le_max_left _ _)).ne')).neg

def value (μ : Measure ℂ) (z : ℂ) := (logPositiveMass μ z).toReal - (logNegativeMass μ z).toReal

theorem clip_parts {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (z w : ℂ) :
    (planeLogKernel z w).toENNReal = ENNReal.ofReal (max 0 (clip r (z,w))) +
      (planeLogKernel z w + ((Real.log r : ℝ) : EReal)).toENNReal ∧
    (-(planeLogKernel z w)).toENNReal = ENNReal.ofReal (max 0 (-clip r (z,w))) := by
  have hlog := Real.log_nonpos hr.le hr'
  by_cases hw : z = w
  · subst w
    simp [planeLogKernel,clip,max_eq_left hr.le,max_eq_left hlog]
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
  rw [Stage3.Proofs.Energy.pair_off 0 hw,← EReal.coe_add,← EReal.coe_neg,EReal.real_coe_toENNReal,
    EReal.real_coe_toENNReal,EReal.real_coe_toENNReal]
  dsimp [clip]
  rcases le_total r ‖z-w‖ with h|h
  · have hle := Real.log_le_log hr h
    simp [max_eq_right h,ENNReal.ofReal_of_nonpos (by linarith : -Real.log ‖z-w‖ + Real.log r ≤ 0),ENNReal.ofReal_max]
  · have hle := Real.log_le_log hd h
    simp only [max_eq_left h,neg_neg,max_eq_right (neg_nonneg.mpr hlog),max_eq_left hlog,ENNReal.ofReal_zero]
    constructor
    · rw [← ENNReal.ofReal_add (neg_nonneg.mpr hlog) (by linarith)]
      congr 1; ring
    · exact ENNReal.ofReal_of_nonpos (hle.trans hlog)

theorem clip_bound (μ : Measure ℂ) [IsFiniteMeasure μ] (hK : IsCompact μ.support)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ z r, 0 < r → μ (Metric.ball z r) ≤ ENNReal.ofReal (C*r))
    (z : ℂ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    logPositiveMass μ z < ⊤ ∧ logNegativeMass μ z < ⊤ ∧
    |value μ z - ∫ w, clip r (z,w) ∂μ| ≤ C*r := by
  let f := fun w => clip r (z,w)
  have hf : Continuous f := (clip_cont hr).comp (continuous_const.prodMk continuous_id)
  let g := fun w => max 0 (f w)
  let h := fun w => max 0 (-f w)
  have hg : Integrable g μ := Stage4.Proofs.SignedEnergy.integrable_compact (continuous_const.max hf) hK Measure.support_mem_ae
  have hh : Integrable h μ := Stage4.Proofs.SignedEnergy.integrable_compact (continuous_const.max hf.neg) hK Measure.support_mem_ae
  let err := ∫⁻ w, (planeLogKernel z w + ((Real.log r : ℝ) : EReal)).toENNReal ∂μ
  have hb' : err ≤ ENNReal.ofReal (C*r) := Truncation.logarithmic_truncation_error μ C hC hb z r hr
  have hfin := lt_of_le_of_lt hb' ENNReal.ofReal_lt_top
  have ep : logPositiveMass μ z = ENNReal.ofReal (∫ w, g w ∂μ) + err := by
    unfold logPositiveMass
    simp_rw [(clip_parts hr hr' z _).1]
    rw [lintegral_add_left (g := fun w => (planeLogKernel z w + ((Real.log r : ℝ) : EReal)).toENNReal)
      (f := fun w => ENNReal.ofReal (g w)) (ENNReal.continuous_ofReal.comp (continuous_const.max hf)).measurable,
      ← ofReal_integral_eq_lintegral_ofReal hg (.of_forall fun _ => le_max_left _ _)]
  have en : logNegativeMass μ z = ENNReal.ofReal (∫ w, h w ∂μ) := by
    unfold logNegativeMass
    simp_rw [(clip_parts hr hr' z _).2]
    exact (ofReal_integral_eq_lintegral_ofReal hh (.of_forall fun _ => le_max_left _ _)).symm
  refine ⟨ep ▸ ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,hfin⟩, en ▸ ENNReal.ofReal_lt_top,?_⟩
  have he : (∫ w, f w ∂μ) = (∫ w, g w ∂μ) - ∫ w, h w ∂μ := by
    rw [← integral_sub hg hh]
    apply integral_congr_ae
    exact .of_forall fun w => by dsimp [g,h]; rcases le_total 0 (f w) with h|h <;> simp [h,neg_nonneg,neg_nonpos]
  change |value μ z - ∫ w, f w ∂μ| ≤ _
  rw [value,ep,en,ENNReal.toReal_add ENNReal.ofReal_ne_top hfin.ne,
    ENNReal.toReal_ofReal (integral_nonneg (f := g) fun _ => le_max_left _ _),
    ENNReal.toReal_ofReal (integral_nonneg (f := h) fun _ => le_max_left _ _),he]
  ring_nf
  simpa only [abs_of_nonneg ENNReal.toReal_nonneg,ENNReal.toReal_ofReal (mul_nonneg hC hr.le)] using
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb')

end ConstrainedGinibre.Stage5.Proofs.Clipped
end
