module

public import ConstrainedGinibre.Stage6.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage6.Proofs.Weight

/-! Stage 6. Normalize. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre.Stage6.Proofs.Normalize

theorem allIn_univ (N : ℕ) : allIn N univ = univ := by ext z; simp [allIn]

theorem wall_pos (N : ℕ) (a : ℝ) : 0 < ginibrePartition N (hardHalfPlane a) := by
  let : Measure.IsOpenPosMeasure normalisedArea := Measure.isOpenPosMeasure_smul volume (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  let : Measure.IsOpenPosMeasure (configArea N) := by unfold configArea; infer_instance
  let z (i : Fin N) : ℂ := ↑(a + 1 + (i.val : ℝ))
  have hinj : Function.Injective z := by
    intro i j h
    have he := congrArg Complex.re h
    simp only [z, Complex.ofReal_re] at he
    exact Fin.ext (by exact_mod_cast (show (i.val : ℝ) = j.val by linarith))
  have hz : 0 < ginibreWeight N z := by
    apply mul_pos
    · apply Finset.prod_pos
      intro i _
      apply Finset.prod_pos
      intro j hj
      exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (fun e => (Finset.mem_filter.mp hj).2.ne (hinj e)))) 2
    · exact Finset.prod_pos fun _ _ => Real.exp_pos _
  have hcoord (i : Fin N) : ∀ᶠ u : Fin N → ℂ in 𝓝 z, a < (u i).re := by
    apply (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply i))).mem_nhds
    change a < a + 1 + (i.val:ℝ)
    linarith [Nat.cast_nonneg (α := ℝ) i.val]
  rw [ginibrePartition, setLIntegral_pos_iff ((Weight.continuous_weight N).measurable.ennreal_ofReal)]
  apply Measure.measure_pos_of_mem_nhds
  filter_upwards [(isOpen_lt continuous_const (Weight.continuous_weight N)).mem_nhds hz,
    Filter.eventually_all.mpr hcoord] with u hu hw
  exact ⟨ENNReal.ofReal_ne_zero_iff.mpr hu, fun i => (hw i).le⟩

theorem ginibreNormalization (N : ℕ) (hN : 0 < N) (a : ℝ) :
    0 < ginibrePartition N univ ∧ ginibrePartition N univ < ⊤ ∧
    0 < ginibrePartition N (hardHalfPlane a) ∧ ginibrePartition N (hardHalfPlane a) < ⊤ ∧
    IsProbabilityMeasure (ginibreEigenvalueLaw N) ∧ IsProbabilityMeasure (ginibreMatrixLaw N) := by
  have hf : ginibrePartition N univ < ⊤ := by
    rw [ginibrePartition, allIn_univ, Measure.restrict_univ]
    exact (lintegral_ofReal_ne_top_iff_integrable (Weight.continuous_weight N).aestronglyMeasurable
      (ae_of_all _ (Weight.weight_nonneg N))).mpr (Weight.integrable_weight N hN) |>.lt_top
  have hle : ginibrePartition N (hardHalfPlane a) ≤ ginibrePartition N univ := by
    unfold ginibrePartition
    rw [allIn_univ]
    exact lintegral_mono_set (subset_univ _)
  have hp := wall_pos N a
  have hpu := hp.trans_le hle
  refine ⟨hpu, hf, hp, hle.trans_lt hf, ⟨?_⟩, Gaussian.matrix_probability N hN⟩
  rw [ginibreEigenvalueLaw, smul_apply, withDensity_apply _ MeasurableSet.univ, smul_eq_mul]
  have he : ginibrePartition N univ = ∫⁻ z in univ, ENNReal.ofReal (ginibreWeight N z) ∂configArea N := by
    rw [ginibrePartition, allIn_univ]
  rw [← he]
  exact ENNReal.inv_mul_cancel hpu.ne' hf.ne

end ConstrainedGinibre.Stage6.Proofs.Normalize
end
