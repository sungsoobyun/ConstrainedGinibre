module

public import ConstrainedGinibre.Stage3.Definitions
public import Mathlib.Tactic

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage3.Proofs.Energy

theorem pair_off (V : ℂ → ℝ≥0) {z w : ℂ} (h : z ≠ w) :
    planeLogKernel z w = ((-Real.log ‖z-w‖ : ℝ) : EReal) := by
  rw [planeLogKernel, edist_dist, dist_eq_norm, ENNReal.log_ofReal_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))]
  simp


theorem weightedPairKernel_spec (V : ℂ → ℝ≥0) (z w : ℂ) :
    0 ≤ weightedPairKernel V z w ∧ weightedPairKernel V z z = ⊤ ∧
    (z ≠ w → planeLogKernel z w = ((-Real.log ‖z-w‖ : ℝ) : EReal)) := by
  have hd : weightedPairKernel V z z = ⊤ := by simp [weightedPairKernel, planeLogKernel]
  refine ⟨?_, hd, pair_off V⟩
  by_cases he : z = w
  · subst w
    simp [hd]
  rw [weightedPairKernel, pair_off V he, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff]
  have hlog := Real.log_le_sub_one_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he))
  have hnorm := norm_sub_le z w
  unfold quadraticField
  nlinarith [sq_nonneg (‖z‖ - 1), sq_nonneg (‖w‖ - 1), (V z).property, (V w).property]

theorem quadraticWeightedEnergy_atom (V : ℂ → ℝ≥0) (hV : Measurable V)
    (ν : ProbabilityMeasure ℂ) (z : ℂ) (hz : 0 < (ν : Measure ℂ) {z}) :
    quadraticWeightedEnergy V (ν : Measure ℂ) = ⊤ := by
  let μ := (ν : Measure ℂ)
  let S : Set (ℂ × ℂ) := {(z,z)}
  have hs : MeasurableSet S := measurableSet_singleton _
  have hp : (μ.prod μ) S ≠ 0 := by
    change μ.prod μ {(z,z)} ≠ 0
    rw [← singleton_prod_singleton, Measure.prod_prod]
    exact mul_ne_zero hz.ne' hz.ne'
  apply top_unique
  calc
    ⊤ = ∫⁻ _ in S, (⊤ : ℝ≥0∞) ∂(μ.prod μ) := by simp [hp]
    _ ≤ ∫⁻ x in S, (weightedPairKernel V x.1 x.2).toENNReal ∂(μ.prod μ) := by
      apply setLIntegral_mono' hs
      intro x hx
      obtain rfl : x = (z,z) := hx
      simp [(weightedPairKernel_spec V z z).2.1]
    _ ≤ _ := setLIntegral_le_lintegral _ _

theorem quadraticWeightedEnergy_split (V : ℂ → ℝ≥0) (hV : Measurable V) (ν : ProbabilityMeasure ℂ)
    (hdiag : ∀ᵐ zw ∂((ν : Measure ℂ).prod (ν : Measure ℂ)), zw.1 ≠ zw.2)
    (hk : Integrable (fun zw : ℂ × ℂ => (planeLogKernel zw.1 zw.2).toReal)
      ((ν : Measure ℂ).prod (ν : Measure ℂ))) (hq : Integrable (quadraticField V) (ν : Measure ℂ)) :
    (quadraticWeightedEnergy V (ν : Measure ℂ) : EReal) =
      (((∫ zw : ℂ × ℂ, (planeLogKernel zw.1 zw.2).toReal ∂((ν : Measure ℂ).prod (ν : Measure ℂ))) +
        (∫ z, quadraticField V z ∂(ν : Measure ℂ)) : ℝ) : EReal) := by
  let μ := (ν : Measure ℂ)
  let k := fun x : ℂ × ℂ => (planeLogKernel x.1 x.2).toReal
  let f := fun x : ℂ × ℂ => k x + (quadraticField V x.1 + quadraticField V x.2) / 2
  have he : ∀ᵐ x ∂μ.prod μ, weightedPairKernel V x.1 x.2 = (f x : EReal) := by
    filter_upwards [hdiag] with x hx
    simp [weightedPairKernel, f, k, pair_off V hx]
  have hn : 0 ≤ᵐ[μ.prod μ] f := by
    filter_upwards [he] with x hx
    exact_mod_cast hx ▸ (weightedPairKernel_spec V x.1 x.2).1
  have h1 := hq.comp_fst μ
  have h2 := hq.comp_snd μ
  have h12 := h1.add h2
  have hi : Integrable f (μ.prod μ) := hk.add (h12.div_const 2)
  have hl : quadraticWeightedEnergy V μ = ENNReal.ofReal (∫ x, f x ∂μ.prod μ) := by
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hi hn]
    apply lintegral_congr_ae
    filter_upwards [he] with x hx
    simp [hx]
  rw [hl, EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg_of_ae hn)]
  congr 1
  change (∫ x, k x + (quadraticField V x.1 + quadraticField V x.2) / 2 ∂μ.prod μ) = _
  have hk' : Integrable k (μ.prod μ) := hk
  have h12' : Integrable (fun x : ℂ × ℂ => quadraticField V x.1 + quadraticField V x.2) (μ.prod μ) := h12
  rw [integral_add hk' (h12'.div_const 2), integral_div, integral_add h1 h2, integral_fun_fst,
    integral_fun_snd]
  simp [μ, k]
  <;> ring

end ConstrainedGinibre.Stage3.Proofs.Energy
end
