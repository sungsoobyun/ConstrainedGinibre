module
public import ConstrainedGinibre.ProofInputs.Stage10F.Discrete
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
@[expose] public noncomputable section
open Set MeasureTheory Filter Metric ConstrainedGinibre
open scoped BigOperators ENNReal Topology
namespace Stage10F

theorem minimum_le {K : Set ℂ} {e : ℝ} (he : (gaussianMinimum K : EReal) = (e : EReal))
    (hK : IsClosed K) (ν : Measure ℂ) [IsProbabilityMeasure ν] (hs : ∀ᵐ x ∂ν, x ∈ K)
    (hd : ∀ᵐ p ∂ν.prod ν, p.1 ≠ p.2) (hL : Integrable logDist (ν.prod ν)) (hQ : Integrable moment ν) :
    e ≤ (∫ z, moment z ∂ν)-(∫ p, logDist p ∂ν.prod ν) := by
  let τ : ProbabilityMeasure ℂ := ⟨ν, inferInstance⟩
  have hs' : ν.support ⊆ K := Measure.support_subset_of_isClosed hK hs
  have hm : gaussianMinimum K ≤ quadraticWeightedEnergy 0 ν :=
    (iInf_le _ τ).trans (le_of_eq (ite_eq_left hs'))
  have hk : Integrable (fun p : ℂ × ℂ => (planeLogKernel p.1 p.2).toReal) (ν.prod ν) := by
    simp_rw [kernel_logDist]; exact hL.neg
  have h := quadraticWeightedEnergy_split 0 measurable_const τ hd hk
    (by change Integrable (quadraticField 0) ν; convert hQ using 1; ext z; simp [quadraticField,moment])
  have h' := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hm
  rw [he] at h'
  change (quadraticWeightedEnergy 0 ν : EReal) = _ at h
  rw [h] at h'
  simp only [kernel_logDist,integral_neg,quadraticField, Pi.zero_apply, NNReal.coe_zero, zero_add, add_zero, τ] at h'
  change (e : EReal) ≤ ((-(∫ p, logDist p ∂ν.prod ν)+(∫ z, ‖z‖^2 ∂ν) : ℝ) : EReal) at h'
  apply EReal.coe_le_coe_iff.mp
  simpa only [moment,sub_eq_add_neg,add_comm, EReal.coe_add,EReal.coe_neg] using h'

def indexLaw (n : ℕ) : Measure (Fin n) := (n : ℝ≥0∞)⁻¹ • Measure.count
instance (n : ℕ) [NeZero n] : IsProbabilityMeasure (indexLaw n) := by
  constructor
  simp [indexLaw, Measure.count_univ, ENat.card_eq_coe_fintype_card, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n)) (ENNReal.natCast_ne_top n)]

theorem index_integral {n : ℕ} (f : Fin n → ℝ) :
    (∫ i, f i ∂indexLaw n) = (n : ℝ)⁻¹ * ∑ i, f i := by
  simp [indexLaw,integral_smul_measure,smul_eq_mul]

theorem finite_int {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) : Integrable f μ :=
  integrableOn_univ.mp (IntegrableOn.of_finite (finite_univ : (univ : Set X).Finite))

theorem index_pair_integral {n : ℕ} [NeZero n] (f : Fin n × Fin n → ℝ) :
    (∫ p, f p ∂(indexLaw n).prod (indexLaw n)) = (n : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, f (i,j) := by
  rw [integral_prod _ (finite_int _ f)]
  simp_rw [index_integral, ← Finset.mul_sum]
  ring
end Stage10F
end
