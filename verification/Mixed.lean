import ConstrainedGinibre

open Set Filter MeasureTheory ConstrainedGinibre
open scoped ENNReal Topology
noncomputable section

-- Read off the actual matrix probability, exposing the entry law, the spectrum,
-- the sign and normalization. The existential witness comes from Theorem 2.1.
example (a : ℝ) (ha : -1 < a ∧ a < Real.sqrt 2) :
    ∃ q : QParam, qWall q = a ∧
      Tendsto (fun N : ℕ =>
        Real.log (((Measure.pi (fun _ : Fin N => Measure.pi (fun _ : Fin N =>
          (ENNReal.ofReal (1 / Real.pi) • (volume : Measure ℂ)).withDensity
            (fun z => ENNReal.ofReal ((N : ℝ) * Real.exp (-(N : ℝ) * ‖z‖^2)))))) :
          Measure (Fin N → Fin N → ℂ)) {M | ∀ z ∈ spectrum ℂ (Matrix.of M), a ≤ z.re}).toReal /
          (N : ℝ)^2) atTop (𝓝 (-mixedRate q)) := by
  obtain ⟨q, hq, _, h⟩ := ginibre_lowerTail a ha
  exact ⟨q, hq, h⟩

-- Use Theorem 2.2 against an arbitrary competitor, including wall-supported
-- probabilities. Both conclusions concern the displayed sum of actual measures.
example (a : ℝ) (ha : -1 < a ∧ a < Real.sqrt 2) :
    ∃ q : QParam, qWall q = a ∧
      let μ := normalisedArea.restrict (hardBulk q) +
        Measure.map (Complex.mk a) ((volume : Measure ℝ).withDensity
          (fun y => ENNReal.ofReal (wallDensity q y)))
      (∀ ν : ProbabilityMeasure ℂ, hardWallEnergy a μ ≤ hardWallEnergy a (ν : Measure ℂ)) ∧
        (∀ η : Measure ℂ, IsHardWallEquilibrium a η → η = μ) := by
  obtain ⟨q, hq, _, _, _, _, h, he⟩ := constrainedEquilibrium_mixed a ha
  refine ⟨q, hq, ?_⟩
  dsimp only
  rw [← he]
  exact ⟨((h _).2 rfl).2, fun η hη => (h η).1 hη⟩

-- Check both endpoints of the global optimizer without calling a probability limit.
example (μ : Measure ℂ) :
    IsHardWallEquilibrium (-1) μ ↔ μ = circularLaw := by
  have hm : (-1 : ℝ) ∉ Ioo (-1) (Real.sqrt 2) := fun h => (lt_irrefl _ h.1)
  simpa [explicitWallFamily, hm] using hardWallEquilibrium_iff_explicitWallFamily (-1) μ

example (μ : Measure ℂ) :
    IsHardWallEquilibrium (Real.sqrt 2) μ ↔
      μ = Measure.map (Complex.mk (Real.sqrt 2))
        ((volume : Measure ℝ).withDensity (fun y => ENNReal.ofReal (wallSemicircleDensity y))) := by
  have h : ¬ Real.sqrt 2 ≤ -1 := by linarith [Real.sqrt_nonneg 2]
  have hm : Real.sqrt 2 ∉ Ioo (-1 : ℝ) (Real.sqrt 2) := fun ht => (lt_irrefl _ ht.2)
  simpa [explicitWallFamily, h, hm] using hardWallEquilibrium_iff_explicitWallFamily (Real.sqrt 2) μ

end
