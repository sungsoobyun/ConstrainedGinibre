module
public import ConstrainedGinibre.ProofInputs.Stage10F.Comparison
@[expose] public noncomputable section
open Set MeasureTheory Filter Metric ConstrainedGinibre
open ConstrainedGinibre.Stage6.Proofs
open scoped Topology ENNReal BigOperators
namespace Stage10F

theorem weight_zero {n : ℕ} {z : Fin n → ℂ} (hz : ¬ Function.Injective z) :
    ginibreWeight n z = 0 := by
  classical
  have hh {i j : Fin n} (h : i < j) (he : z i = z j) : ginibreWeight n z = 0 := by
    unfold ginibreWeight
    apply mul_eq_zero_of_left
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    apply Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j,h⟩)
    simp [he]
  unfold Function.Injective at hz
  push Not at hz
  obtain ⟨i,j,he,hij⟩ := hz
  rcases lt_or_gt_of_ne hij with h|h
  · exact hh h he
  · exact hh h he.symm

theorem log_partition_upper {n : ℕ} {K : Set ℂ} (hK : MeasurableSet K)
    (hz : 0 < (lebesguePartition n K).toReal) {A : ℝ}
    (h : ∀ z : Fin n → ℂ, Function.Injective z → z ∈ allIn n K →
      logWeight z ≤ A - ∑ i, moment (z i)) :
    Real.log (lebesguePartition n K).toReal ≤ A + n*Real.log Real.pi := by
  let g (z : ℂ) := Real.exp (-moment z)
  let G (z : Fin n → ℂ) := Real.exp A * ∏ i, g (z i)
  have hg : Integrable g volume := by simpa [g,moment] using Gaussian.gaussian_integrable (b:=1) zero_lt_one
  have hG : Integrable G volume := (Integrable.fintype_prod (μ:=fun _ : Fin n => (volume : Measure ℂ))
    (f:=fun _ => g) (fun _ => hg)).const_mul _
  have hn (z : Fin n → ℂ) : 0 ≤ G z := mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  have he (z : Fin n → ℂ) (hk : z ∈ allIn n K) : ginibreWeight n z ≤ G z := by
    by_cases hi : Function.Injective z
    · rw [← exp_logWeight hi]
      apply (Real.exp_le_exp.mpr (h z hi hk)).trans_eq
      simp only [G, g, sub_eq_add_neg, Real.exp_add, ← Finset.sum_neg_distrib, Real.exp_sum]
    · rw [weight_zero hi]; exact hn z
  have hm := Weight.continuous_weight n
  have hset : MeasurableSet (allIn n K) := by
    change MeasurableSet {z : Fin n → ℂ | ∀ i, z i ∈ K}
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    exact (measurable_pi_apply i) hK
  have hbound : lebesguePartition n K ≤ ENNReal.ofReal (Real.exp A * Real.pi^n) := by
    unfold lebesguePartition
    calc
      _ ≤ ∫⁻ z in allIn n K, ENNReal.ofReal (G z) :=
        lintegral_mono_ae ((ae_restrict_mem hset).mono fun z hk => ENNReal.ofReal_le_ofReal (he z hk))
      _ ≤ ∫⁻ z, ENNReal.ofReal (G z) := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hG (ae_of_all _ hn)]
        congr 1
        unfold G
        rw [integral_const_mul, integral_fintype_prod_volume_eq_pow g, Fintype.card_fin]
        have hπ : (∫ z, g z) = Real.pi := by simpa [g,moment] using Gaussian.gaussian_integral (b:=1) zero_lt_one
        rw [hπ]
  have hpos : 0 < Real.exp A * Real.pi^n := mul_pos (Real.exp_pos _) (pow_pos Real.pi_pos _)
  have hR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [ENNReal.toReal_ofReal hpos.le] at hR
  have hlog := Real.log_le_log hz hR
  rwa [Real.log_mul (Real.exp_pos _).ne' (pow_pos Real.pi_pos _).ne',Real.log_exp,Real.log_pow] at hlog
end Stage10F
end
