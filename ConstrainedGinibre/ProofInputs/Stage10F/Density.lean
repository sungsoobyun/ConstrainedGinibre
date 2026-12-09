module
public import ConstrainedGinibre.ProofInputs.Stage10F.Discrete
public import ConstrainedGinibre.Stage3.Proofs.FiniteEnergy
@[expose] public noncomputable section
open Set MeasureTheory Filter Metric
open scoped BigOperators ENNReal Topology
namespace Stage10F

private def nearInv : ℂ → ℝ := (ball (0:ℂ) 1).indicator (fun z => ‖z‖⁻¹)
private theorem nearInv_meas : Measurable nearInv := Measurable.indicator (by fun_prop) measurableSet_ball
private theorem nearInv_nn (z : ℂ) : 0 ≤ nearInv z := indicator_nonneg (fun _ _ => by positivity) _
private theorem nearInv_integrable : Integrable nearInv volume := by
  apply (integrable_indicator_iff measurableSet_ball).2
  apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1) (by simp) (by simp) _ (by fun_prop)
  exact ae_of_all _ fun x => by simp [Real.rpow_neg_one,abs_of_nonneg]

theorem density_log {μ ν : Measure ℂ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (hd : ν ≤ c • volume)
    (hm : Integrable moment μ) (hn : Integrable moment ν) :
    (∀ᵐ p ∂μ.prod ν, p.1 ≠ p.2) ∧ Integrable logDist (μ.prod ν) := by
  have ha : ν ≪ (volume : Measure ℂ) := (Measure.absolutelyContinuous_of_le hd).trans Measure.smul_absolutelyContinuous
  have hdiag : ∀ᵐ p ∂μ.prod ν, p.1 ≠ p.2 := by
    apply (Measure.ae_prod_iff_ae_ae (by measurability)).2
    apply ae_of_all; intro x
    have hx : ∀ᵐ y ∂ν, y ≠ x := ha.ae_le (Measure.ae_ne volume x)
    exact hx.mono fun _ hy => Ne.symm hy
  refine ⟨hdiag, ?_⟩
  have hg : Integrable (fun p : ℂ × ℂ => nearInv (p.1-p.2)) (μ.prod ν) := by
    apply (lintegral_ofReal_ne_top_iff_integrable
      (nearInv_meas.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun p => nearInv_nn (p.1-p.2))).mp
    change (∫⁻ a : ℂ × ℂ, ENNReal.ofReal (nearInv (a.1-a.2)) ∂μ.prod ν) ≠ ⊤
    rw [lintegral_prod _ (show AEMeasurable (fun a : ℂ × ℂ => ENNReal.ofReal (nearInv (a.1-a.2))) _ from ((ENNReal.measurable_ofReal.comp nearInv_meas).comp (measurable_fst.sub measurable_snd)).aemeasurable)]
    apply ne_top_of_le_ne_top (b := ∫⁻ _ : ℂ, c * (∫⁻ v, ENNReal.ofReal (nearInv v) ∂volume) ∂μ)
    · rw [lintegral_const, measure_univ, mul_one, ← ofReal_integral_eq_lintegral_ofReal nearInv_integrable (ae_of_all _ nearInv_nn)]
      exact ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top
    · apply lintegral_mono
      intro z
      refine (lintegral_mono' hd (le_refl _)).trans_eq ?_
      rw [lintegral_smul_measure]
      congr 1
      exact (volume.measurePreserving_sub_left z).lintegral_comp (ENNReal.measurable_ofReal.comp nearInv_meas)
  have h1 : Integrable (fun p : ℂ × ℂ => moment p.1) (μ.prod ν) := hm.comp_fst ν
  have h2 : Integrable (fun p : ℂ × ℂ => moment p.2) (μ.prod ν) := hn.comp_snd μ
  apply (hg.add ((integrable_const 2).add (h1.add h2))).mono' logDist_meas.aestronglyMeasurable
  filter_upwards [hdiag] with p hp
  let d := ‖p.1-p.2‖
  have hpos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
  change |Real.log d| ≤ nearInv (p.1-p.2) + (2 + (‖p.1‖^2 + ‖p.2‖^2))
  apply abs_le.mpr
  constructor
  · by_cases hd1 : d < 1
    · rw [nearInv, indicator_of_mem (mem_ball_zero_iff.mpr hd1)]; change _ ≤ Real.log d
      have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at hl
      dsimp [d] at *; nlinarith [sq_nonneg ‖p.1‖,sq_nonneg ‖p.2‖]
    · have := Real.log_nonneg (le_of_not_gt hd1)
      nlinarith [nearInv_nn (p.1-p.2),sq_nonneg ‖p.1‖,sq_nonneg ‖p.2‖]
  · have hl := Real.log_le_sub_one_of_pos hpos
    have ht : d ≤ ‖p.1‖ + ‖p.2‖ := norm_sub_le _ _
    nlinarith [nearInv_nn (p.1-p.2),sq_nonneg (‖p.1‖-1),sq_nonneg (‖p.2‖-1)]
end Stage10F
end
