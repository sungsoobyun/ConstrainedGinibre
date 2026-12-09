module

public import ConstrainedGinibre.Stage4.Frozen.CompactLogEnergySplit
import Mathlib.Tactic

/-! Real translations of the logarithmic interaction and of the quadratic energy. -/

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
namespace ConstrainedGinibre
noncomputable section

private theorem compactSupport_map_continuous {μ : Measure ℂ} (hK : IsCompact μ.support)
    {f : ℂ → ℂ} (hf : Continuous f) : IsCompact (μ.map f).support := by
  apply (hK.image hf).of_isClosed_subset Measure.isClosed_support
  apply Measure.support_subset_of_isClosed (hK.image hf).isClosed
  apply (ae_map_iff (p := fun y => y ∈ f '' μ.support) hf.measurable.aemeasurable
    (hK.image hf).isClosed.measurableSet).2
  filter_upwards [Measure.support_mem_ae (μ := μ)] with z hz
  exact mem_image_of_mem _ hz

/-- Translating both particles preserves both signs of the logarithmic interaction,
including the infinite value at coincident particles. -/
public theorem compactLogEnergy_map_add_real (μ : ProbabilityMeasure ℂ) (h : ℝ) :
    compactLogEnergy ((μ : Measure ℂ).map (fun z => z + (h : ℂ))) =
      compactLogEnergy (μ : Measure ℂ) := by
  let f (z : ℂ) := z + (h : ℂ)
  have hf : Continuous f := continuous_id.add continuous_const
  have hp := (hf.prodMap hf).measurable
  have hk := Stage4.Proofs.SignedEnergy.log_cont
  unfold compactLogEnergy
  rw [Measure.map_prod_map _ _ hf.measurable hf.measurable]
  rw [lintegral_map
      (f := fun v : ℂ × ℂ => (planeLogKernel v.1 v.2).toENNReal)
      (EReal.continuous_toENNReal.comp hk).measurable hp,
    lintegral_map (f := fun v : ℂ × ℂ => (-(planeLogKernel v.1 v.2)).toENNReal)
      (EReal.continuous_toENNReal.comp hk.neg).measurable hp]
  simp only [Prod.map_fst, Prod.map_snd, f, planeLogKernel, edist_add_right]

/-- Translating a compactly supported probability by a real displacement changes
the quadratic energy by twice the displacement times the horizontal mean plus its square. -/
public theorem quadraticWeightedEnergy_map_add_real (μ : ProbabilityMeasure ℂ)
    (hK : IsCompact (μ : Measure ℂ).support) (h : ℝ) :
    (quadraticWeightedEnergy 0 ((μ : Measure ℂ).map (fun z => z + (h : ℂ))) : EReal) =
      (quadraticWeightedEnergy 0 (μ : Measure ℂ) : EReal) +
        ((2 * h * (∫ z : ℂ, z.re ∂(μ : Measure ℂ)) + h^2 : ℝ) : EReal) := by
  let f (z : ℂ) := z + (h : ℂ)
  have hf : Continuous f := continuous_id.add continuous_const
  let ν : ProbabilityMeasure ℂ := μ.map f
  have hn : IsCompact (ν : Measure ℂ).support := compactSupport_map_continuous hK hf
  have hi := Stage4.Proofs.SignedEnergy.integrable_compact (μ := (μ : Measure ℂ))
    (f := fun z : ℂ => ‖z‖^2) (by fun_prop) hK Measure.support_mem_ae
  have hr := Stage4.Proofs.SignedEnergy.integrable_compact Complex.continuous_re hK
    (Measure.support_mem_ae (μ := (μ : Measure ℂ)))
  have sq (z : ℂ) : ‖f z‖ ^ 2 = ‖z‖^2 + 2*h*z.re + h^2 := by
    simp only [f, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im,add_zero]
    ring
  have H : (∫ z, ‖z‖^2 ∂(ν : Measure ℂ)) =
      (∫ z, ‖z‖^2 ∂(μ : Measure ℂ)) + (2*h*(∫ z : ℂ, z.re ∂(μ : Measure ℂ)) + h^2) := by
    change (∫ z, ‖z‖^2 ∂((μ : Measure ℂ).map f)) = _
    rw [integral_map hf.measurable.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun z : ℂ => ‖z‖^2) _)]
    simp_rw [sq]
    rw [integral_add (f := fun z : ℂ => ‖z‖ ^ 2 + 2*h*z.re) (g := fun _ => h^2)
        (hi.add (hr.const_mul (2*h))) (integrable_const _),
      integral_add hi (hr.const_mul (2*h)),integral_const_mul,integral_const]
    simp
    ring
  change (quadraticWeightedEnergy 0 (ν : Measure ℂ) : EReal) = _
  rw [(compactLogEnergy_split ν hn).2,(compactLogEnergy_split μ hK).2,H,EReal.coe_add,add_assoc]
  rw [show compactLogEnergy (ν : Measure ℂ) = _ from compactLogEnergy_map_add_real μ h]

/-- At finite energy, the translation correction equals the actual energy difference. -/
public theorem quadraticWeightedEnergy_map_add_real_sub (μ : ProbabilityMeasure ℂ)
    (hK : IsCompact (μ : Measure ℂ).support)
    (hE : quadraticWeightedEnergy 0 (μ : Measure ℂ) < ⊤) (h : ℝ) :
    (quadraticWeightedEnergy 0 ((μ : Measure ℂ).map (fun z => z + (h : ℂ))) : EReal) -
      (quadraticWeightedEnergy 0 (μ : Measure ℂ) : EReal) =
        ((2*h*(∫ z : ℂ, z.re ∂(μ : Measure ℂ)) + h^2 : ℝ) : EReal) := by
  rw [quadraticWeightedEnergy_map_add_real μ hK h, ← EReal.coe_ennreal_toReal hE.ne,
    ← EReal.coe_add, ← EReal.coe_sub]
  congr 1
  ring

end
end ConstrainedGinibre
