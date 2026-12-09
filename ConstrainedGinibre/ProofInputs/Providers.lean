module
public import ConstrainedGinibre.ProofInputs.EnergyStrict
public import ConstrainedGinibre.ProofInputs.Transport

@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre Papers.arxiv_2608_11813
open scoped ENNReal NNReal Topology
namespace Stage10B

/-- Transport the Euler–Lagrange certificate, then use strict uniqueness in the equality case. -/
theorem frostman : QuadraticFrostmanPrinciple := by
  constructor
  intro V μ u ℓ hV _hGrowth hμ _hCompact hfin _hucont hu heq hge ν hne
  let := hμ
  have hm := field_meas hV
  have hdom := field_ge V
  have hfinite : rieszEnergy 0 (field V) (μ.map coords) ≠ ⊤ := by
    rw [energy_coords]
    exact fun h ↦ hfin.ne (EReal.coe_ennreal_eq_top_iff.mp h)
  have hcert : IsRieszEquilibriumMeasure 0 (field V) (μ.map coords) := by
    apply isRieszEquilibriumMeasure_of_eulerLagrange_support (C := 1) (by norm_num) one_pos hm hdom hfinite
      (S := coords.symm ⁻¹' μ.support) (c := ℓ)
    · rw [Measure.map_apply coords.measurable (coords.symm.measurable μ.isClosed_support.measurableSet).compl]
      change μ ((coords ⁻¹' (coords.symm ⁻¹' μ.support))ᶜ) = 0
      rw [show coords ⁻¹' (coords.symm ⁻¹' μ.support) = μ.support from coords.toEquiv.preimage_symm_preimage _]
      exact Measure.measure_compl_support
    · intro x hx
      obtain ⟨z, rfl⟩ := coords.surjective x
      simp only [mem_preimage, MeasurableEquiv.symm_apply_apply] at hx
      simpa [potential_coords hu, field] using heq z hx
    · intro x
      obtain ⟨z, rfl⟩ := coords.surjective x
      rw [potential_coords hu, field, MeasurableEquiv.symm_apply_apply, ← EReal.coe_mul, ← EReal.coe_add]
      exact_mod_cast hge z
  let η := (ν : Measure ℂ).map coords
  have hmin := hcert.2.2 η (by dsimp [η]; infer_instance)
  have hle : quadraticWeightedEnergy V μ ≤ quadraticWeightedEnergy V ν := by
    simpa only [η, energy_coords, EReal.coe_ennreal_le_coe_ennreal_iff] using hmin
  refine lt_of_le_of_ne hle (fun he ↦ hne ?_)
  have he' : rieszEnergy 0 (field V) η = rieszEnergy 0 (field V) (μ.map coords) := by
    simp only [η, energy_coords, he]
  have hη : IsRieszEquilibriumMeasure 0 (field V) η := by
    refine ⟨by dsimp [η]; infer_instance, he' ▸ hfinite, ?_⟩
    intro ω hω
    rw [he']
    exact hcert.2.2 ω hω
  exact (MeasurableEquiv.map_measurableEquiv_injective coords)
    (isRieszEquilibriumMeasure_unique (s := 0) (by norm_num) one_pos hm hdom hη hcert)

/-- A normalized ball gives a finite competitor for every measurable conductor containing it. -/
theorem finiteCompetitor (K : Set ℂ) (hK : MeasurableSet K) (z : ℂ) (r : ℝ) (hr : 0 < r)
    (hball : Metric.ball z r ⊆ K) :
    ∃ ω : Measure Plane, IsProbabilityMeasure ω ∧
      ω (coords.symm ⁻¹' K)ᶜ = 0 ∧ rieszEnergy 0 (field 0) ω ≠ ⊤ := by
  let S := coords.symm ⁻¹' K
  let Q := field 0
  have hS : MeasurableSet S := coords.symm.measurable hK
  have hsball : Metric.ball (coords z) r ⊆ S := by
    intro x hx
    obtain ⟨y, rfl⟩ := coords.surjective x
    apply (show y ∈ K → coords y ∈ S by simp [S])
    apply hball
    change dist (Complex.orthonormalBasisOneI.repr y) (Complex.orthonormalBasisOneI.repr z) < r at hx
    simpa using hx
  let B := Metric.ball (coords z) r
  let ω : Measure Plane := (volume B)⁻¹ • volume.restrict B
  have hballData : IsProbabilityMeasure ω ∧ rieszEnergy 0 Q ω ≠ ⊤ := by
    apply rieszEnergy_ball_ne_top (by decide : 1 ≤ 2) (by norm_num) (M_V := (‖coords z‖ + r)^2) hr
    intro x hx
    obtain ⟨y, rfl⟩ := coords.surjective x
    have hl : ‖coords y‖ ≤ ‖coords z‖ + r :=
      norm_le_norm_add_const_of_dist_le (Metric.mem_ball.mp hx).le
    have hy : ‖coords y‖ = ‖y‖ := Complex.orthonormalBasisOneI.repr.norm_map _
    simp only [Q, field, MeasurableEquiv.symm_apply_apply, quadraticField, Pi.zero_apply, NNReal.coe_zero,
      add_zero, EReal.coe_le_coe_iff]
    exact pow_le_pow_left₀ (norm_nonneg _) (hy ▸ hl) 2
  have hw : ω Sᶜ = 0 := by
    have he : Sᶜ ∩ B = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ h ↦ h.1 (hsball h.2))
    simp [ω, Measure.restrict_apply hS.compl, he]
  exact ⟨ω, hballData.1, hw, hballData.2⟩

/-- The midpoint argument on all probabilities concentrated on the specified closed set. -/
theorem gaussianUnique : ClosedGaussianUniquenessPrinciple := by
  constructor
  intro K hK ⟨z,r,hr,hball⟩ μ ν hμ hν
  let S : Set Plane := coords.symm ⁻¹' K
  let Q := field 0
  have hS : MeasurableSet S := coords.symm.measurable hK.measurableSet
  have hin (η : ProbabilityMeasure ℂ) (h : (η : Measure ℂ) Kᶜ = 0) :
      ((η : Measure ℂ).map coords) Sᶜ = 0 := by
    rw [Measure.map_apply coords.measurable hS.compl]
    change (η : Measure ℂ) ((coords ⁻¹' (coords.symm ⁻¹' K))ᶜ) = 0
    rw [show coords ⁻¹' (coords.symm ⁻¹' K) = K from coords.toEquiv.preimage_symm_preimage _]
    exact h
  have hminimal (η : ProbabilityMeasure ℂ) (h : MinimisesGaussianOn K η) :
      ∀ ω : Measure Plane, IsProbabilityMeasure ω → ω Sᶜ = 0 →
      rieszEnergy 0 Q ((η : Measure ℂ).map coords) ≤ rieszEnergy 0 Q ω := by
    intro ω hω hw
    let := hω
    let ρ : ProbabilityMeasure ℂ := ⟨ω.map coords.symm, inferInstance⟩
    have hρK : (ρ : Measure ℂ) Kᶜ = 0 := by
      change (ω.map coords.symm) Kᶜ = 0
      rw [Measure.map_apply coords.symm.measurable hK.measurableSet.compl]
      exact hw
    have hb := h.2 ρ hρK
    have ht := energy_coords 0 (ρ : Measure ℂ)
    change rieszEnergy 0 Q ((ω.map coords.symm).map coords) = _ at ht
    rw [MeasurableEquiv.map_map_symm] at ht
    rw [ht, energy_coords]
    exact_mod_cast hb
  obtain ⟨ω, hω, hw, hωfin⟩ := finiteCompetitor K hK.measurableSet z r hr hball
  have finite (η : ProbabilityMeasure ℂ) (h : MinimisesGaussianOn K η) :
      rieszEnergy 0 Q ((η : Measure ℂ).map coords) ≠ ⊤ :=
    ne_top_of_le_ne_top hωfin (hminimal η h ω hω hw)
  apply ProbabilityMeasure.toMeasure_injective
  apply MeasurableEquiv.map_measurableEquiv_injective coords
  exact equal_of_minimal_on (s := 0) (C := 1) (by norm_num) one_pos (field_meas continuous_zero)
    (field_ge 0) S (finite μ hμ) (finite ν hν) (hin μ hμ.1) (hin ν hν.1) (hminimal μ hμ) (hminimal ν hν)

end Stage10B
end
