module
public import ConstrainedGinibre.ProofInputs.Stage10F.Trial
public import ConstrainedGinibre.Stage6.Proofs.Normalize
public import ConstrainedGinibre.Stage6.Proofs.Area

@[expose] public noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators ENNReal Topology
open ConstrainedGinibre
namespace Stage10F
open ConstrainedGinibre.Stage6.Proofs

theorem pi_mono (μ ν : Measure ℂ) [SigmaFinite μ] [SigmaFinite ν] (h : μ ≤ ν) (n : ℕ) :
    Measure.pi (fun _ : Fin n => μ) ≤ Measure.pi (fun _ : Fin n => ν) := by
  induction n with
  | zero => rw [Measure.pi_of_empty, Measure.pi_of_empty]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℂ) 0
    have hm := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm e
    have hn := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) 0).symm e
    rw [← hm.map_eq, ← hn.map_eq]
    exact Measure.map_mono (Measure.prod_mono h ih) e.symm.measurable

theorem pi_density_bound (μ : Measure ℂ) [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 < c)
    (h : μ ≤ ENNReal.ofReal c • volume) (n : ℕ) :
    Measure.pi (fun _ : Fin n => μ) ≤ ENNReal.ofReal c ^ n • (volume : Measure (Fin n → ℂ)) := by
  let scaledVol := ENNReal.ofReal c • (volume : Measure ℂ)
  letI : IsLocallyFiniteMeasure scaledVol := volume.isLocallyFiniteMeasure_smul ENNReal.ofReal_ne_top
  refine (pi_mono μ scaledVol h n).trans_eq ?_
  apply Measure.pi_eq
  intro s _
  simp [scaledVol, volume_pi, Measure.pi_pi, Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

theorem partition_finite (n : ℕ) (hn : 0 < n) (K : Set ℂ) :
    lebesguePartition n K < ⊤ := by
  have h := Area.partition_area_scaling n univ MeasurableSet.univ
  have hf := (Normalize.ginibreNormalization n hn 0).2.1
  apply lt_of_le_of_lt (b := lebesguePartition n univ)
  · unfold lebesguePartition
    rw [Normalize.allIn_univ]
    exact lintegral_mono_set (subset_univ _)
  · rw [h]; exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hf

theorem bounded_weight (n : ℕ) (z : Fin n → ℂ) :
    ginibreWeight n z ≤ ((3 : ℝ) ^ (2*n)) ^ n := by
  refine (Weight.weight_bound n z).trans ?_
  rw [show ((3:ℝ)^(2*n))^n = ∏ _ : Fin n, (3:ℝ)^(2*n) by simp]
  apply Finset.prod_le_prod₀
  · intros; positivity
  · intro i hi
    apply mul_le_of_le_one_right (by positivity)
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)

/-- Jensen comparison for a product trial law with density bounded by a fixed constant. -/
theorem trial_bound {n : ℕ} (hn : 0 < n) {K : Set ℂ} (hK : MeasurableSet K)
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (hs : ∀ᵐ x ∂μ, x ∈ K)
    {c : ℝ} (hc : 0 < c) (hd : μ ≤ ENNReal.ofReal c • volume)
    (hdiag : ∀ᵐ p ∂μ.prod μ, p.1 ≠ p.2) (hL : Integrable logDist (μ.prod μ)) (hQ : Integrable moment μ) :
    Real.exp ((n : ℝ) * (n-1 : ℕ) * (∫ p, logDist p ∂μ.prod μ) -
      (n : ℝ)^2 * (∫ z, moment z ∂μ)) ≤ c^n * (lebesguePartition n K).toReal := by
  classical
  let P := Measure.pi (fun _ : Fin n => μ)
  have hpair : ∀ᵐ z ∂P, Function.Injective z := by
    have ha (i j : Fin n) : ∀ᵐ z ∂P, i ≠ j → z i ≠ z j := by
      by_cases h : i = j
      · simp [h]
      · filter_upwards [(pairPreserving μ h).quasiMeasurePreserving.ae hdiag] with z hz
        exact fun _ => hz
    filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (ha i))] with z hz
    exact fun i j hij => by by_contra h; exact hz i j h hij
  have ha : ∀ᵐ z ∂P, z ∈ allIn n K := by
    exact ae_all_iff.mpr (fun i => (measurePreserving_eval (fun _ : Fin n => μ) i).quasiMeasurePreserving.ae hs)
  have hw : Integrable (ginibreWeight n) P := Integrable.of_bound
    (Weight.continuous_weight n).aestronglyMeasurable _ (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (Weight.weight_nonneg n z)]; exact bounded_weight n z)
  have he : (Real.exp ∘ @logWeight n) =ᵐ[P] ginibreWeight n := hpair.mono fun _ h => exp_logWeight h
  obtain ⟨hI,hE⟩ := expect_logWeight (n:=n) μ hL hQ
  rw [← hE]
  apply le_trans (convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ => mem_univ _) hI (hw.congr he.symm))
  change (∫ z, (Real.exp ∘ logWeight) z ∂P) ≤ _
  rw [integral_congr_ae he]
  have hbound : (∫⁻ z, ENNReal.ofReal (ginibreWeight n z) ∂P) ≤ ENNReal.ofReal c ^ n * lebesguePartition n K := by
    calc
      _ = ∫⁻ z in allIn n K, ENNReal.ofReal (ginibreWeight n z) ∂P := by rw [Measure.restrict_eq_self_of_ae_mem ha]
      _ ≤ ∫⁻ z in allIn n K, ENNReal.ofReal (ginibreWeight n z) ∂(ENNReal.ofReal c ^ n • volume) :=
        lintegral_mono' (Measure.restrict_mono_measure (pi_density_bound μ hc hd n) _) le_rfl
      _ = _ := by rw [Measure.restrict_smul, lintegral_smul_measure]; rfl
  rw [← ofReal_integral_eq_lintegral_ofReal hw (ae_of_all _ (Weight.weight_nonneg n))] at hbound
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (partition_finite n hn K).ne) hbound
  simpa [ENNReal.toReal_ofReal (integral_nonneg (Weight.weight_nonneg n)), ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hc.le] using ht
end Stage10F
end
