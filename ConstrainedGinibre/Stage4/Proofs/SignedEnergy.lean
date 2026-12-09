module

public import ConstrainedGinibre.Stage4.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage3.Proofs.Energy
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage4.Proofs.SignedEnergy

def negPart (v : ℂ × ℂ) : ℝ := Real.log (max 1 ‖v.1-v.2‖)

def avField (v : ℂ × ℂ) : ℝ := (‖v.1‖^2 + ‖v.2‖^2)/2

theorem av_cont : Continuous avField := by unfold avField; fun_prop

theorem av_nonneg (v : ℂ × ℂ) : 0 ≤ avField v := by unfold avField; positivity

theorem neg_cont : Continuous negPart := by
  unfold negPart
  exact (continuous_const.max ((continuous_fst.sub continuous_snd).norm)).log
    fun _ => (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'

theorem log_cont : Continuous (fun v : ℂ × ℂ => planeLogKernel v.1 v.2) :=
  (ENNReal.continuous_log.comp (continuous_fst.edist continuous_snd)).neg

theorem neg_eq (v : ℂ × ℂ) :
    (-(planeLogKernel v.1 v.2)).toENNReal = ENNReal.ofReal (negPart v) := by
  rcases v with ⟨z,w⟩
  by_cases he : z = w
  · subst w; simp [negPart,planeLogKernel]
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  rw [Stage3.Proofs.Energy.pair_off 0 he]
  change (-((-Real.log ‖z-w‖ : ℝ) : EReal)).toENNReal = ENNReal.ofReal (Real.log (max 1 ‖z-w‖))
  rw [← EReal.coe_neg, neg_neg, EReal.real_coe_toENNReal]
  rcases le_total ‖z-w‖ 1 with h|h
  · simp [max_eq_left h,ENNReal.ofReal_of_nonpos (Real.log_nonpos hd.le h)]
  · rw [max_eq_right h]

theorem integrable_compact {α : Type*} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α]
    [T2Space α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf : Continuous f)
    {K : Set α} (hK : IsCompact K) (hmem : K ∈ ae μ) : Integrable f μ := by
  have h := hf.continuousOn.integrableOn_compact (μ := μ) hK
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hmem] at h

theorem prod_mem {μ : Measure ℂ} [IsFiniteMeasure μ] {K : Set ℂ} (h : K ∈ ae μ) :
    K ×ˢ K ∈ ae (μ.prod μ) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae h,
    Measure.quasiMeasurePreserving_snd.tendsto_ae h] with v h1 h2
  exact ⟨h1,h2⟩

theorem neg_lintegral (μ : Measure ℂ) [IsFiniteMeasure μ] (hK : IsCompact μ.support) :
    (∫⁻ v, (-(planeLogKernel v.1 v.2)).toENNReal ∂μ.prod μ) =
      ENNReal.ofReal (∫ v, negPart v ∂μ.prod μ) := by
  simp_rw [neg_eq]
  exact (ofReal_integral_eq_lintegral_ofReal
    (integrable_compact neg_cont (hK.prod hK) (prod_mem Measure.support_mem_ae))
    (.of_forall fun v => Real.log_nonneg (le_max_left _ _))).symm

theorem pair_sum (v : ℂ × ℂ) :
    (weightedPairKernel 0 v.1 v.2).toENNReal + (-(planeLogKernel v.1 v.2)).toENNReal =
      (planeLogKernel v.1 v.2).toENNReal + ENNReal.ofReal (avField v) := by
  rcases v with ⟨z,w⟩
  by_cases he : z = w
  · subst w; simp [weightedPairKernel,planeLogKernel]
  let l := -Real.log ‖z-w‖
  have hlog : planeLogKernel z w = (l : EReal) := Stage3.Proofs.Energy.pair_off 0 he
  have hw : weightedPairKernel 0 z w = ((l + avField (z,w) : ℝ) : EReal) := by
    simp [weightedPairKernel,hlog,quadraticField,avField]
  have hw0 : 0 ≤ l + avField (z,w) := by
    exact_mod_cast (hw ▸ (weightedPairKernel_spec 0 z w).1)
  simp only [hw,hlog,← EReal.coe_neg,EReal.real_coe_toENNReal]
  by_cases hl : 0 ≤ l
  · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hl),add_zero,ENNReal.ofReal_add hl (av_nonneg _)]
  · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hl),zero_add,← ENNReal.ofReal_add hw0 (by linarith)]
    congr 1; ring

theorem compactLogEnergy_split (ν : ProbabilityMeasure ℂ) (hK : IsCompact (ν : Measure ℂ).support) :
    (∫⁻ zw : ℂ × ℂ, (-(planeLogKernel zw.1 zw.2)).toENNReal
      ∂((ν : Measure ℂ).prod (ν : Measure ℂ))) < ⊤ ∧
    (quadraticWeightedEnergy 0 (ν : Measure ℂ) : EReal) = compactLogEnergy (ν : Measure ℂ) +
      ((∫ z, ‖z‖ ^ 2 ∂(ν : Measure ℂ)) : ℝ) := by
  let μ := (ν : Measure ℂ)
  let πμ := μ.prod μ
  have hneg := neg_lintegral μ hK
  have hq : Integrable (fun z : ℂ => ‖z‖^2) μ :=
    integrable_compact (by fun_prop) hK Measure.support_mem_ae
  have h1 := hq.comp_fst μ
  have h2 := hq.comp_snd μ
  have hf : Integrable avField πμ := (h1.add h2).div_const 2
  have hm : (∫⁻ v, ENNReal.ofReal (avField v) ∂πμ) = ENNReal.ofReal (∫ z, ‖z‖^2 ∂μ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf (.of_forall av_nonneg)]
    congr 1
    change (∫ v : ℂ × ℂ, (‖v.1‖^2 + ‖v.2‖^2)/2 ∂μ.prod μ) = _
    rw [integral_div, integral_add h1 h2, integral_fun_fst (fun z : ℂ => ‖z‖^2), integral_fun_snd (fun z : ℂ => ‖z‖^2)]
    simp [μ] <;> ring
  have hi := lintegral_congr (μ := πμ) pair_sum
  rw [lintegral_add_right (g := fun v : ℂ × ℂ => (-(planeLogKernel v.1 v.2)).toENNReal) _ (EReal.continuous_toENNReal.comp log_cont.neg).measurable,
    lintegral_add_right (g := fun v => ENNReal.ofReal (avField v)) _ (ENNReal.continuous_ofReal.comp av_cont).measurable,hm] at hi
  have he := congrArg ((↑) : ℝ≥0∞ → EReal) hi
  simp only [EReal.coe_ennreal_add,EReal.coe_ennreal_ofReal,max_eq_left (integral_nonneg (fun z : ℂ => sq_nonneg ‖z‖))] at he
  have hfin : (∫⁻ v, (-(planeLogKernel v.1 v.2)).toENNReal ∂πμ) < ⊤ := by
    rw [hneg]; exact ENNReal.ofReal_lt_top
  refine ⟨hfin,?_⟩
  let N := ∫⁻ v, (-(planeLogKernel v.1 v.2)).toENNReal ∂πμ
  change (quadraticWeightedEnergy 0 μ : EReal) + (N : EReal) = _ at he
  change (quadraticWeightedEnergy 0 μ : EReal) = (_ - (N : EReal)) + _
  rw [← EReal.coe_ennreal_toReal hfin.ne] at he ⊢
  rw [← EReal.add_sub_cancel_right (a := (quadraticWeightedEnergy 0 μ : EReal)) (b := N.toReal), he]
  simp only [sub_eq_add_neg,add_right_comm]
  rfl

end ConstrainedGinibre.Stage4.Proofs.SignedEnergy
end
