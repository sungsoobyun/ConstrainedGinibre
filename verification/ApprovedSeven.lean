import ConstrainedGinibre

open MeasureTheory Set Filter ConstrainedGinibre
open scoped Topology ENNReal

example : ∀ a : ℝ, (gaussianMinimum (hardHalfPlane a) : EReal) =
    ((3/4 + fullRate a : ℝ) : EReal) := gaussianMinimum_hardHalfPlane

example : ∀ a : ℝ, Tendsto (fun n : ℕ =>
    scaledLog n (ginibreMatrixLaw n (matrixHalfPlane n a))) atTop (𝓝 (-fullRate a)) :=
  ginibreMatrixLaw_lowerTail_all

example : ∀ a : ℝ, Tendsto (fun n : ℕ =>
    scaledLog n (ginibreEigenvalueLaw n (allIn n (hardHalfPlane a)))) atTop (𝓝 (-fullRate a)) :=
  ginibreEigenvalueLaw_lowerTail_all

example : Tendsto (fun n : ℕ => scaledLog n (ginibreMatrixLaw n (matrixHalfPlane n (-1))))
    atTop (𝓝 0) := by
  simpa [fullRate] using ginibreMatrixLaw_lowerTail_all (-1)

example :
    (gaussianMinimum (hardHalfPlane (Real.sqrt 2)) : EReal) =
      ((3/4 + 2 + Real.log 2/2 : ℝ) : EReal) := by
  have hn : ¬ Real.sqrt 2 ≤ -1 := by linarith [Real.sqrt_nonneg 2]
  rw [gaussianMinimum_hardHalfPlane]
  simp [fullRate,hn,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), add_assoc]

example : Tendsto (fun n : ℕ =>
    scaledLog n (ginibreMatrixLaw n (matrixHalfPlane n (Real.sqrt 2))))
    atTop (𝓝 (-(2 + Real.log 2/2))) := by
  have hn : ¬ Real.sqrt 2 ≤ -1 := by linarith [Real.sqrt_nonneg 2]
  simpa [fullRate,hn,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] using
    ginibreMatrixLaw_lowerTail_all (Real.sqrt 2)

example (μ : ProbabilityMeasure ℂ) (h : ℝ) :
    compactLogEnergy ((μ : Measure ℂ).map (fun z => z + (h : ℂ))) =
    compactLogEnergy (μ : Measure ℂ) := compactLogEnergy_map_add_real μ h

example (μ : ProbabilityMeasure ℂ) (K : IsCompact (μ : Measure ℂ).support) (h : ℝ) :
    (quadraticWeightedEnergy 0 ((μ : Measure ℂ).map (fun z => z + (h : ℂ))) : EReal) =
    (quadraticWeightedEnergy 0 (μ : Measure ℂ) : EReal) +
      ((2*h*(∫ z : ℂ, z.re ∂(μ : Measure ℂ)) + h^2 : ℝ) : EReal) :=
  quadraticWeightedEnergy_map_add_real μ K h

example (μ : ProbabilityMeasure ℂ) (K : IsCompact (μ : Measure ℂ).support)
    (hf : quadraticWeightedEnergy 0 (μ : Measure ℂ) < ⊤) (h : ℝ) :
    (quadraticWeightedEnergy 0 ((μ : Measure ℂ).map (fun z => z + (h : ℂ))) : EReal) -
    (quadraticWeightedEnergy 0 (μ : Measure ℂ) : EReal) =
      ((2*h*(∫ z : ℂ, z.re ∂(μ : Measure ℂ)) + h^2 : ℝ) : EReal) :=
  quadraticWeightedEnergy_map_add_real_sub μ K hf h

example (m : Ici (0 : ℝ) → ProbabilityMeasure ℂ) (ν : ProbabilityMeasure ℂ)
    (hw : Tendsto m atTop (𝓝 ν)) (K : Set ℂ) (hK : IsCompact K)
    (hm : ∀ᶠ t in atTop, (m t : Measure ℂ).support ⊆ K) :
    Tendsto (fun t => (m t).prod (m t)) atTop (𝓝 (ν.prod ν)) ∧
    compactLogEnergy (ν : Measure ℂ) ≤ liminf (fun t => compactLogEnergy (m t : Measure ℂ)) atTop ∧
    Tendsto (fun t => ∫ z, ‖z‖^2 ∂(m t : Measure ℂ)) atTop
      (𝓝 (∫ z, ‖z‖^2 ∂(ν : Measure ℂ))) ∧
    quadraticWeightedEnergy 0 (ν : Measure ℂ) ≤
      liminf (fun t => quadraticWeightedEnergy 0 (m t : Measure ℂ)) atTop :=
  compactEnergy_limits_of_eventually_supported m ν hw K hK hm

-- The totalised ellipse API on the two zero axes.
example (c : ℝ) : closedAxisEllipse c 0 0 = univ := by
  ext z
  simp [closedAxisEllipse]

example (c B : ℝ) : closedAxisEllipse c 0 B = {z : ℂ | (z.im / B)^2 ≤ 1} := by
  ext z
  simp [closedAxisEllipse]

example (c A : ℝ) : closedAxisEllipse c A 0 = {z : ℂ | ((z.re - c) / A)^2 ≤ 1} := by
  ext z
  simp [closedAxisEllipse]
