module
public import ConstrainedGinibre.ProofInputs.LogC
@[expose] public noncomputable section
open MeasureTheory ConstrainedGinibre Complex Set Filter
open scoped Topology NNReal
namespace Stage10C

private theorem log_le_increment {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hle : a-b ≤ d) :
    Real.log a - Real.log b ≤ d * b⁻¹ := by
  rw [← Real.log_div ha.ne' hb.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos ha hb)).trans ?_
  rw [← div_eq_mul_inv]
  apply (sub_le_iff_le_add).mpr
  rw [div_add_one hb.ne', div_le_div_iff_of_pos_right hb]
  linarith

theorem log_increment {y z w : ℂ} (hy : y ≠ w) (hz : z ≠ w) :
    |logK y w - logK z w| ≤ ‖y-z‖*(‖(y-w)⁻¹‖+‖(z-w)⁻¹‖) := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  have hq := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have h₁ : ‖y-w‖-‖z-w‖ ≤ ‖y-z‖ := by simpa using norm_sub_norm_le (y-w) (z-w)
  have h₂ : ‖z-w‖-‖y-w‖ ≤ ‖y-z‖ := by simpa [norm_sub_rev z y] using norm_sub_norm_le (z-w) (y-w)
  have ha := log_le_increment hp hq h₁
  have hb := log_le_increment hq hp h₂
  simp only [logK, norm_inv, mul_add]
  exact abs_le.mpr ⟨by linarith [mul_nonneg (norm_nonneg (y-z)) (inv_nonneg.mpr hp.le)],
    by linarith [mul_nonneg (norm_nonneg (y-z)) (inv_nonneg.mpr hq.le)]⟩

def remK (y z w : ℂ) : ℝ :=
  ‖y-z‖⁻¹ * ‖logK y w - logK z w - D (z-w)⁻¹ (y-z)‖

theorem rem_nonneg (y z w : ℂ) : 0 ≤ remK y z w :=
  mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)

theorem rem_meas (y z : ℂ) : Measurable (remK y z) := by
  unfold remK logK
  simp only [D_apply]
  fun_prop

theorem rem_bound {y z w : ℂ} (hy : y ≠ w) (hz : z ≠ w) :
    remK y z w ≤ 3 * ‖(z-w)⁻¹‖ + ‖(y-w)⁻¹-(z-w)⁻¹‖ := by
  by_cases he : y=z
  · subst y
    simp [remK]
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hD : ‖D (z-w)⁻¹ (y-z)‖ ≤ ‖(z-w)⁻¹‖ * ‖y-z‖ := by
    simp only [D_apply, norm_neg, Real.norm_eq_abs, ← norm_mul]
    exact Complex.abs_re_le_norm _
  have ht := norm_sub_le (logK y w - logK z w) (D (z-w)⁻¹ (y-z))
  have hl := log_increment hy hz
  change ‖logK y w - logK z w‖ ≤ _ at hl
  unfold remK
  calc _ ≤ ‖y-z‖⁻¹ * (‖y-z‖ * (‖(y-w)⁻¹‖ + ‖(z-w)⁻¹‖) + ‖(z-w)⁻¹‖ * ‖y-z‖) :=
      mul_le_mul_of_nonneg_left (ht.trans (add_le_add hl hD)) (inv_nonneg.mpr hp.le)
    _ = ‖(y-w)⁻¹‖ + 2 * ‖(z-w)⁻¹‖ := by field_simp; ring
    _ ≤ _ := by linarith [norm_sub_norm_le (y-w)⁻¹ (z-w)⁻¹]

theorem tendsto_rem_integral {ρ : ℂ → ℝ≥0} (hρ : BoundedCompactDensity ρ) (z : ℂ) :
    Tendsto (fun y => ∫ w, remK y z w ∂densityMeasure ρ) (𝓝 z) (𝓝 0) := by
  let μ := densityMeasure ρ
  let b := fun w : ℂ => 3 * ‖(z-w)⁻¹‖
  let e := fun y w : ℂ => ‖(y-w)⁻¹ - (z-w)⁻¹‖
  have hb : Integrable b μ := (inv_integrable hρ z).norm.const_mul 3
  have he (y) : Integrable (e y) μ := ((inv_integrable hρ y).sub (inv_integrable hρ z)).norm
  have hb0 (w) : 0 ≤ b w := by dsimp [b]; positivity
  have hne (y : ℂ) : ∀ᵐ w ∂μ, y ≠ w :=
    (measure_eq_zero_iff_ae_notMem.mp (cauchy_value hρ y).1).mono (fun _ h => Ne.symm h)
  have hmin (y : ℂ) : Integrable (fun w => min (remK y z w) (b w)) μ :=
    hb.mono' (((rem_meas y z).min (by dsimp [b]; fun_prop : Measurable b)).aestronglyMeasurable) (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (rem_nonneg _ _ _) (hb0 _))]
      exact min_le_right _ _)
  have ht : Tendsto (fun y => ∫ w, min (remK y z w) (b w) ∂μ) (𝓝 z) (𝓝 0) := by
    have hlim (w : ℂ) (hz : z ≠ w) : Tendsto (fun y => remK y z w) (𝓝 z) (𝓝 0) :=
      hasFDerivAt_iff_tendsto.mp (kernel_deriv hz)
    have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝 z)
      (F := fun y w => min (remK y z w) (b w)) (f := fun _ => 0) b
      (.of_forall fun y => (hmin y).1) (.of_forall fun y => ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (rem_nonneg _ _ _) (hb0 _))]
        exact min_le_right _ _) hb ((hne z).mono fun w hz => by
          simpa [min_eq_left (hb0 w)] using (hlim w hz).min (tendsto_const_nhds (x := b w)))
    simpa using h
  apply squeeze_zero (fun _ => integral_nonneg fun _ => rem_nonneg _ _ _) _ (by simpa using ht.add (shift_density hρ z))
  intro y
  rw [← integral_add (hmin y) (he y)]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => rem_nonneg _ _ _) ((hmin y).add (he y))
  filter_upwards [hne y, hne z] with w hy hz
  change remK y z w ≤ min _ _ + e y w
  rcases le_total (remK y z w) (b w) with h | h
  · rw [min_eq_left h]; exact le_add_of_nonneg_right (norm_nonneg _)
  · rw [min_eq_right h]; exact rem_bound hy hz

theorem hasFDerivAt_U {ρ : ℂ → ℝ≥0} (hρ : BoundedCompactDensity ρ) (z : ℂ) :
    HasFDerivAt (U ρ) (D (C ρ z)) z := by
  rw [hasFDerivAt_iff_tendsto]
  apply squeeze_zero (fun y => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) _ (tendsto_rem_integral hρ z)
  intro y
  have h_i := (inv_integrable hρ z).mul_const (y-z)
  have hd : Integrable (fun w => D (z-w)⁻¹ (y-z)) (densityMeasure ρ) :=
    (Complex.reCLM.integrable_comp h_i).neg
  have hid : D (C ρ z) (y-z) = ∫ w, D (z-w)⁻¹ (y-z) ∂densityMeasure ρ := by
    simp only [D_apply, C, integral_neg]
    congr 1
    rw [← integral_mul_const]
    exact (Complex.reCLM.integral_comp_comm h_i).symm
  rw [hid, U, U, ← integral_sub (logK_integrable hρ y) (logK_integrable hρ z),
    ← integral_sub (f := fun w => logK y w - logK z w) ((logK_integrable hρ y).sub (logK_integrable hρ z)) hd]
  simp only [remK, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr (norm_nonneg _))

theorem newtonianDensity : NewtonianDensityPrinciple := by
  constructor
  intro ρ hρ
  exact ⟨U ρ, contDiff_one_iff_hasFDerivAt.mpr ⟨_, continuous_D.comp (continuous_C hρ), hasFDerivAt_U hρ⟩,
    log_value hρ, fun z => ⟨C ρ z, cauchy_value hρ z, fun h => by rw [(hasFDerivAt_U hρ z).fderiv]; rfl⟩⟩
end Stage10C
end
