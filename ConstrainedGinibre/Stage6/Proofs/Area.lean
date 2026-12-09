module

public import ConstrainedGinibre.Stage6.Definitions
public import Mathlib.Tactic

/-! Stage 6. Area. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre.Stage6.Proofs.Area

theorem partition_area_scaling (N : ℕ) (K : Set ℂ) (hK : MeasurableSet K) :
    lebesguePartition N K = (ENNReal.ofReal Real.pi) ^ N * ginibrePartition N K := by
  have hpos := Real.pi_pos
  have hi : ENNReal.ofReal Real.pi * ENNReal.ofReal (1 / Real.pi) = 1 := by
    rw [← ENNReal.ofReal_mul hpos.le]
    simp [hpos.ne']
  have hv (s : Set ℂ) : (volume : Measure ℂ) s = ENNReal.ofReal Real.pi * normalisedArea s := by
    simp only [normalisedArea, smul_apply, smul_eq_mul, ← mul_assoc, hi, one_mul]
  let : IsLocallyFiniteMeasure normalisedArea := volume.isLocallyFiniteMeasure_smul ENNReal.ofReal_ne_top
  have he : Measure.pi (fun _ : Fin N => (volume : Measure ℂ)) =
      ENNReal.ofReal Real.pi ^ N • configArea N := by
    apply Measure.pi_eq
    intro s _
    simp only [configArea, smul_apply, smul_eq_mul, Measure.pi_pi]
    conv_rhs => enter [2, i]; rw [hv]
    simp [Finset.prod_mul_distrib]
  unfold lebesguePartition ginibrePartition
  rw [he, Measure.restrict_smul, lintegral_smul_measure]
  rfl

end ConstrainedGinibre.Stage6.Proofs.Area
end
