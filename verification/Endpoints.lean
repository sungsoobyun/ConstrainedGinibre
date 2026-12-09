import ConstrainedGinibre

open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal
noncomputable section

-- The infimum is over all supported probabilities. Expose the fallback for
-- inadmissible competitors so a defined numeric rate cannot stand in for it.
example (a : ℝ) :
    ((⨅ μ : ProbabilityMeasure ℂ, if (μ : Measure ℂ).support ⊆ {z : ℂ | a ≤ z.re}
        then quadraticWeightedEnergy 0 (μ : Measure ℂ) else ⊤ : ℝ≥0∞) : EReal) =
      ((3 / 4 + fullRate a : ℝ) : EReal) := by
  classical
  exact gaussianMinimum_hardHalfPlane a

-- Consume each global law with the event expressed on the original carrier.
private abbrev matrixSeq (a : ℝ) (N : ℕ) : ℝ :=
  Real.log (((Measure.pi (fun _ : Fin N => Measure.pi (fun _ : Fin N =>
    (ENNReal.ofReal (1 / Real.pi) • (volume : Measure ℂ)).withDensity
      (fun z => ENNReal.ofReal ((N : ℝ) * Real.exp (-(N : ℝ) * ‖z‖^2)))))) :
    Measure (Fin N → Fin N → ℂ)) {M | ∀ z ∈ spectrum ℂ (Matrix.of M), a ≤ z.re}).toReal /
    (N : ℝ)^2

private abbrev configSeq (a : ℝ) (N : ℕ) : ℝ :=
  Real.log (((ginibrePartition N univ)⁻¹ • (configArea N).withDensity
    (fun z => ENNReal.ofReal (ginibreWeight N z))) {z | ∀ i : Fin N, a ≤ (z i).re}).toReal /
    (N : ℝ)^2

private theorem numericalLimits (a : ℝ) :
    Tendsto (matrixSeq a) atTop (𝓝 (-fullRate a)) ∧
    Tendsto (configSeq a) atTop (𝓝 (-fullRate a)) :=
  ⟨ginibreMatrixLaw_lowerTail_all a, ginibreEigenvalueLaw_lowerTail_all a⟩

example :
    (gaussianMinimum (hardHalfPlane (-1)) : EReal) = ((3/4 : ℝ) : EReal) ∧
    Tendsto (matrixSeq (-1)) atTop (𝓝 0) ∧ Tendsto (configSeq (-1)) atTop (𝓝 0) := by
  simpa [fullRate] using And.intro (gaussianMinimum_hardHalfPlane (-1)) (numericalLimits (-1))

example : let c := Real.sqrt 2
    (gaussianMinimum (hardHalfPlane c) : EReal) = ((3/4 + (2 + Real.log 2/2) : ℝ) : EReal) ∧
    Tendsto (matrixSeq c) atTop (𝓝 (-(2 + Real.log 2/2))) ∧
    Tendsto (configSeq c) atTop (𝓝 (-(2 + Real.log 2/2))) := by
  have hc : ¬ Real.sqrt 2 ≤ -1 := by linarith [Real.sqrt_nonneg 2]
  simpa [fullRate,hc,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] using
    And.intro (gaussianMinimum_hardHalfPlane (Real.sqrt 2)) (numericalLimits (Real.sqrt 2))

end
