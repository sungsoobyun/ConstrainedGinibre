module
public import ConstrainedGinibre.ProofInputs.WeakC
public import ConstrainedGinibre.Stage3.Frozen.DbarWeylPrinciple
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
@[expose] public noncomputable section
open MeasureTheory ConstrainedGinibre Complex Set Filter Metric ContinuousLinearMap
open scoped Convolution Topology ENNReal
namespace Stage10C

theorem weak_test_zero {Ω K : Set ℂ} {f g φ : ℂ → ℂ} (ho : IsOpen Ω)
    (hw : HasWeakDbarOn f (fun _ => 0) Ω) (hk : K ⊆ Ω) (he : EqOn g f K)
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ K) : ∫ w, g w * dbar φ w = 0 := by
  have hh := hw.2.2 φ hφ hc (hs.trans hk)
  simp only [zero_mul, integral_zero, neg_zero, normalisedArea, Measure.restrict_smul,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / Real.pi)] at hh
  have hh' : (∫ w in Ω, f w * dbar φ w) = 0 := (smul_eq_zero.mp hh).resolve_left (by positivity)
  rw [← hh', ← integral_indicator ho.measurableSet]
  apply integral_congr_ae
  apply ae_of_all
  intro w
  by_cases h : w ∈ tsupport φ
  · simp [hk (hs h), he (hs h)]
  · have hz : dbar φ w = 0 := by simp [dbar, fderiv_of_notMem_tsupport ℝ h]
    by_cases hΩ : w ∈ Ω <;> simp [hΩ,hz]

abbrev action := (lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)

theorem smooth_holomorphic {Ω K : Set ℂ} {f g : ℂ → ℂ} (ho : IsOpen Ω)
    (hw : HasWeakDbarOn f (fun _ => 0) Ω) (hk : K ⊆ Ω) (he : EqOn g f K)
    (hg : LocallyIntegrable g) (b : ContDiffBump (0 : ℂ)) (z : ℂ)
    (hz : closedBall z b.rOut ⊆ K) :
    DifferentiableAt ℂ (b.normed volume ⋆[action] g) z := by
  let k := b.normed (volume : Measure ℂ)
  have ks : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) k := b.contDiff_normed
  have kd : Continuous (fderiv ℝ k) := (b.contDiff_normed (n := 1)).continuous_fderiv one_ne_zero
  let φ := fun w : ℂ => ((k (z-w) : ℝ) : ℂ)
  have hφ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) φ := Complex.ofRealCLM.contDiff.comp (ks.comp (contDiff_const.sub contDiff_id))
  have ts : tsupport φ ⊆ closedBall z b.rOut := by
    apply closure_minimal _ isClosed_closedBall
    intro w hw
    by_contra hn
    have hj : z-w ∉ tsupport k := by simpa [k, b.tsupport_normed_eq, mem_closedBall, dist_eq_norm, norm_sub_rev] using hn
    exact hw (by simp [φ, image_eq_zero_of_notMem_tsupport hj])
  have zero := weak_test_zero ho hw hk he hφ (isCompact_closedBall z b.rOut |>.of_isClosed_subset (isClosed_tsupport φ) ts) (ts.trans hz)
  let A := fun w => (action.flip.precompR ℂ) (g w) (fderiv ℝ k (z-w))
  have ai : Integrable A := (b.hasCompactSupport_normed.fderiv ℝ).convolutionExists_right (action.flip.precompR ℂ) hg kd z
  have ha := (b.hasCompactSupport_normed (μ := volume)).hasFDerivAt_convolution_right action.flip hg (b.contDiff_normed (n := 1)) z
  rw [convolution_flip] at ha
  have evalA (v : ℂ) : (∫ w, A w) v = ∫ w, ((fderiv ℝ k (z-w) v : ℝ) : ℂ) * g w := by
    rw [ContinuousLinearMap.integral_apply ai]
    rfl
  have dp (w : ℂ) : dbar φ w = (-(2:ℂ)⁻¹) * (((fderiv ℝ k (z-w) 1 : ℝ) : ℂ) +
      I * ((fderiv ℝ k (z-w) I : ℝ) : ℂ)) := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp w (((ks.differentiable (by simp)).differentiableAt.hasFDerivAt (x := z-w)).comp w
      ((hasFDerivAt_const z w).sub (hasFDerivAt_id w)))
    change HasFDerivAt φ _ w at h
    simp [dbar,h.fderiv,ContinuousLinearMap.comp_apply]
    ring
  have av (v : ℂ) : Integrable (fun w => ((fderiv ℝ k (z-w) v : ℝ) : ℂ) * g w) := (ContinuousLinearMap.apply ℝ ℂ v).integrable_comp ai
  have eq0 : (-(2:ℂ)⁻¹) * (((∫ w, A w) 1) + I * ((∫ w, A w) I)) = 0 := by
    rw [evalA, evalA, ← integral_const_mul, ← integral_add (av _) ((av _).const_mul I), ← integral_const_mul, ← zero]
    apply integral_congr_ae
    exact ae_of_all _ fun w => by simp only [dp]; ring
  apply (ha.complexOfReal_hasFDerivAt ?_).differentiableAt
  change (∫ w, A w) I = I * (∫ w, A w) 1
  have e := (mul_eq_zero.mp eq0).resolve_left (by norm_num)
  linear_combination (norm := (ring_nf; simp [I_sq])) -I * e
private def approximateBump (n : ℕ) : ContDiffBump (0 : ℂ) :=
  ⟨(1 / (n + 1 : ℝ)) / 2, 1 / (n + 1 : ℝ), by positivity, half_lt_self (by positivity)⟩

theorem dbarWeyl : DbarWeylPrinciple := by
  constructor
  intro Ω f ho hf hw x hx
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  let r := R / 3
  have hr : 0 < r := by dsimp [r]; positivity
  let K := closedBall x (2*r)
  have hk : K ⊆ Ω := fun z hz => hsub (show dist z x < R by
    change dist z x ≤ 2*r at hz; dsimp [r] at hz; linarith)
  have hbK : ball x r ⊆ K := fun z hz => by
    change dist z x ≤ 2*r
    exact (mem_ball.mp hz).le.trans (by linarith)
  let g := K.indicator f
  have he : EqOn g f K := fun z hz => indicator_of_mem hz _
  have gi : Integrable g := (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
    (ContinuousOn.integrableOn_compact (isCompact_closedBall x (2*r)) (hf.mono hk))
  let F := fun n : ℕ => (approximateBump n).normed volume ⋆[action] g
  have hl : Tendsto (fun n => (approximateBump n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ha : ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) (ball x r) := by
    filter_upwards [hl.eventually_lt_const hr] with n hn
    intro z hz
    apply (smooth_holomorphic ho hw hk he gi.locallyIntegrable _ z ?_).differentiableWithinAt
    intro w hw'
    change dist w x ≤ 2*r
    exact (dist_triangle w z x).trans (by linarith [mem_closedBall.mp hw', mem_ball.mp hz])
  have hconv : TendstoLocallyUniformlyOn F f atTop (ball x r) := by
    apply isOpen_ball.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
    intro z hz
    have hcont := (hf z (hk (hbK hz))).continuousAt (ho.mem_nhds (hk (hbK hz)))
    have gcont : Tendsto g (𝓝 z) (𝓝 (f z)) :=
      hcont.congr' (by filter_upwards [isOpen_ball.mem_nhds hz] with w hw' using (he (hbK hw')).symm)
    have hprod : Tendsto (fun q : ℕ × ℂ => F q.1 q.2) (atTop ×ˢ 𝓝 z) (𝓝 (f z)) :=
      ContDiffBump.convolution_tendsto_right (φ := fun q : ℕ × ℂ => approximateBump q.1)
        (g := fun _ => g) (hl.comp tendsto_fst) (.of_forall fun _ => gi.aestronglyMeasurable)
        (gcont.comp tendsto_snd) tendsto_snd
    exact ((hcont.tendsto.comp tendsto_snd).prodMk_nhds hprod).mono_right (nhds_le_uniformity _)
  exact ((hconv.differentiableOn ha isOpen_ball x (mem_ball_self hr)).differentiableAt
    (ball_mem_nhds x hr)).differentiableWithinAt
end Stage10C
end
