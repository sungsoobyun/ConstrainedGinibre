module

public import ConstrainedGinibre.Stage6.Definitions
public import Mathlib.Tactic

/-! Stage 6. Ratio. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre.Stage6.Proofs.Ratio

theorem allIn_measurable (N : ℕ) {K : Set ℂ} (hK : MeasurableSet K) :
    MeasurableSet (allIn N K) := by
  have h : allIn N K = ⋂ i : Fin N, (fun z : Fin N → ℂ => z i) ⁻¹' K := by
    ext z
    simp [allIn]
  rw [h]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i) hK

theorem allIn_perm (N : ℕ) (K : Set ℂ) (σ : Equiv.Perm (Fin N)) (z : Fin N → ℂ) :
    z ∈ allIn N K ↔ z ∘ σ ∈ allIn N K := by
  constructor
  · intro h i
    exact h (σ i)
  · intro h i
    simpa using h (σ.symm i)

theorem halfPlane_partition_ratio (N : ℕ) (hN : 0 < N) (a : ℝ) :
    MeasurableSet (allIn N (hardHalfPlane a)) ∧
    ginibreEigenvalueLaw N (allIn N (hardHalfPlane a)) =
      ginibrePartition N (hardHalfPlane a) / ginibrePartition N univ := by
  have hm := allIn_measurable N (hardHalfPlane_admissible a).1.measurableSet
  refine ⟨hm, ?_⟩
  simp only [ginibreEigenvalueLaw, smul_apply, withDensity_apply _ hm,
    ginibrePartition, smul_eq_mul, div_eq_mul_inv, mul_comm]

end ConstrainedGinibre.Stage6.Proofs.Ratio
end
