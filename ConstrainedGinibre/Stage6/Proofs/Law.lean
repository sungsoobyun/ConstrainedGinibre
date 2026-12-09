module

public import ConstrainedGinibre.Stage6.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage6.Proofs.Spectral
public import ConstrainedGinibre.Stage6.Proofs.Normalize
public import ConstrainedGinibre.Stage6.Proofs.Ratio

/-! Stage 6. Law. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre.Stage6.Proofs.Law

theorem gaussianPartition_exact (law : GinibreEigenvalueLawPrinciple) (N : ℕ) (hN : 0 < N) :
    (ginibrePartition N univ).toReal =
      (N.factorial : ℝ) * (∏ j ∈ Finset.range N, (j.factorial : ℝ)) / (N : ℝ) ^ (N * (N+1) / 2) := by
  let c : ℝ := (N.factorial : ℝ) * (∏ j ∈ Finset.range N, (j.factorial : ℝ)) / (N : ℝ) ^ (N*(N+1)/2)
  have hc : 0 < c := by dsimp [c]; positivity
  let : IsProbabilityMeasure (ginibreMatrixLaw N) := Gaussian.matrix_probability N hN
  have he := law.event_mass N hN univ MeasurableSet.univ (fun _ _ => Iff.rfl)
    (by rw [Spectral.event_all]; exact MeasurableSet.univ)
  rw [Spectral.event_all, measure_univ] at he
  have hn : ginibrePartition N univ = ∫⁻ z in univ, ENNReal.ofReal (ginibreWeight N z) ∂configArea N := by
    rw [ginibrePartition, Normalize.allIn_univ]
  rw [← hn] at he
  change 1 = ginibrePartition N univ / ENNReal.ofReal c at he
  have hr := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_one, ENNReal.toReal_div, ENNReal.toReal_ofReal hc.le] at hr
  exact (div_eq_iff hc.ne').mp hr.symm |>.trans (one_mul _)

theorem matrixHalfPlane_law (law : GinibreEigenvalueLawPrinciple) (N : ℕ) (hN : 0 < N) (a : ℝ) :
    MeasurableSet (matrixHalfPlane N a) ∧
    ginibreMatrixLaw N (matrixHalfPlane N a) = ginibreEigenvalueLaw N (allIn N (hardHalfPlane a)) := by
  have hm := Spectral.measurable_wall N a
  have h := Ratio.halfPlane_partition_ratio N hN a
  have he := law.event_mass N hN _ h.1 (Ratio.allIn_perm N (hardHalfPlane a))
    (by rw [Spectral.event_wall]; exact hm)
  rw [Spectral.event_wall] at he
  have hn := Normalize.ginibreNormalization N hN a
  have hd := congrArg ENNReal.ofReal (gaussianPartition_exact law N hN)
  rw [ENNReal.ofReal_toReal hn.2.1.ne] at hd
  refine ⟨hm, ?_⟩
  rw [h.2, hd]
  exact he

end ConstrainedGinibre.Stage6.Proofs.Law
end
