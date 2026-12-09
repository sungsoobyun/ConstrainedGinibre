module
public import ConstrainedGinibre.ProofInputs.EnergyDefs
public import ConstrainedGinibre.Stage3.Frozen.WeightedPairKernelSpec
public import ConstrainedGinibre.Stage3.Frozen.QuadraticFrostmanPrinciple
public import ConstrainedGinibre.Stage4.Frozen.ClosedGaussianUniquenessPrinciple
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

@[expose] public noncomputable section
open Set Filter MeasureTheory Papers.arxiv_2608_11813 ConstrainedGinibre
open scoped ENNReal NNReal Topology
namespace Stage10B

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def coords : ℂ ≃ᵐ Plane := Complex.orthonormalBasisOneI.repr.toHomeomorph.toMeasurableEquiv
def field (V : ℂ → ℝ≥0) (x : Plane) : EReal := (quadraticField V (coords.symm x) : EReal)

theorem kernel_coords (z w : ℂ) :
    rieszKernel 0 (coords z - coords w) = planeLogKernel z w := by
  change rieszKernel 0 (Complex.orthonormalBasisOneI.repr z - Complex.orthonormalBasisOneI.repr w) = _
  rw [← map_sub]
  by_cases h : z = w
  · subst w
    simp [rieszKernel, planeLogKernel]
  · have hn : Complex.orthonormalBasisOneI.repr (z-w) ≠ 0 := (Complex.orthonormalBasisOneI.repr.map_ne_zero_iff).mpr (sub_ne_zero.mpr h)
    rw [rieszKernel_of_ne_zero 0 hn, rieszKernelReal_zero, LinearIsometryEquiv.norm_map]
    exact ((weightedPairKernel_spec 0 z w).2.2 h).symm

theorem potential_coords {μ : Measure ℂ} {u : ℂ → ℝ}
    (hu : ∀ z, HasLogPotentialValue μ z (u z : EReal)) (z : ℂ) :
    rieszPotential 0 (μ.map coords) (coords z) = (u z : EReal) := by
  rw [rieszPotential_def, erealIntegral_def, lintegral_map_equiv, lintegral_map_equiv]
  have swap (w : ℂ) : planeLogKernel w z = planeLogKernel z w := by rw [planeLogKernel, planeLogKernel, edist_comm]
  simp_rw [kernel_coords, swap]
  exact (hu z).2.symm

theorem pair_coords (V : ℂ → ℝ≥0) (z w : ℂ) :
    rieszKernel 0 (coords z - coords w) + ((1 / 2 : ℝ) : EReal) * (field V (coords z) + field V (coords w)) =
    weightedPairKernel V z w := by
  simp only [kernel_coords, field, MeasurableEquiv.symm_apply_apply, weightedPairKernel,
    ← EReal.coe_add, ← EReal.coe_mul]
  congr 2
  ring

theorem energy_coords (V : ℂ → ℝ≥0) (μ : Measure ℂ) [SFinite μ] :
    rieszEnergy 0 (field V) (μ.map coords) = (quadraticWeightedEnergy V μ : EReal) := by
  rw [rieszEnergy_def, erealIntegral_def, Measure.map_prod_map _ _ coords.measurable coords.measurable]
  change (((∫⁻ p, _ ∂(μ.prod μ).map (coords.prodCongr coords)) : ℝ≥0∞) : EReal) -
    (((∫⁻ p, _ ∂(μ.prod μ).map (coords.prodCongr coords)) : ℝ≥0∞) : EReal) = _
  rw [lintegral_map_equiv, lintegral_map_equiv]
  let k := fun p : ℂ × ℂ => rieszKernel 0 (coords p.1 - coords p.2) + ((1 / 2 : ℝ) : EReal) * (field V (coords p.1) + field V (coords p.2))
  change (((∫⁻ p, (k p).toENNReal ∂μ.prod μ) : ℝ≥0∞) : EReal) - (((∫⁻ p, (-(k p)).toENNReal ∂μ.prod μ) : ℝ≥0∞) : EReal) = _
  simp only [k, pair_coords]
  have hz (p : ℂ × ℂ) : (-(weightedPairKernel V p.1 p.2)).toENNReal = 0 :=
    EReal.toENNReal_eq_zero_iff.mpr (EReal.neg_le_zero.mpr (weightedPairKernel_spec V p.1 p.2).1)
  simp [hz, quadraticWeightedEnergy]

theorem field_meas {V : ℂ → ℝ≥0} (hV : Continuous V) : Measurable (field V) := by
  unfold field quadraticField
  fun_prop (disch := first | exact coords.symm.measurable | exact hV.measurable)

theorem field_ge (V : ℂ → ℝ≥0) (x : Plane) : quadPotential 1 x ≤ field V x := by
  obtain ⟨z, rfl⟩ := coords.surjective x
  simp only [field, MeasurableEquiv.symm_apply_apply, quadPotential_def, one_mul, quadraticField,
    EReal.coe_le_coe_iff]
  change ‖Complex.orthonormalBasisOneI.repr z‖ ^ 2 ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact le_add_of_nonneg_right (V z).property

end Stage10B
end
