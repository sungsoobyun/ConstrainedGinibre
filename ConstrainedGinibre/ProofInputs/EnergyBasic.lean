module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sung-Soo Byun, Yong-Woo Lee, Eui Yoo,
   "Confinement transitions in half-space constrained Riesz gases", arXiv:2608.11813 (v1),
   https://arxiv.org/abs/2608.11813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Modified for Stage 10B: selected source declarations, changed imports and ported proofs to Lean 4.37.0-rc2. Google DeepMind, formal-papers-2026, 8cd73ceae7ea5b64c09aafdc37ce69971b5175cc. Apache-2.0 (see LICENSE.DeepMind). -/
public import ConstrainedGinibre.ProofInputs.EnergyDefs
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Regular
@[expose] public noncomputable section
namespace Papers.arxiv_2608_11813
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology RealInnerProductSpace
private lemma ereal_sub_toENNReal_add_neg {y : EReal} {m : ℝ} (hm : (m : EReal) ≤ y) :
    (y - (m : EReal)).toENNReal + (-y).toENNReal + ENNReal.ofReal m =
      y.toENNReal + ENNReal.ofReal (-m) := by
  induction y using EReal.rec with
  | bot => exact absurd hm (not_le_of_gt (EReal.bot_lt_coe m))
  | top => simp
  | coe r =>
    have hmr : m ≤ r := EReal.coe_le_coe_iff.mp hm
    rw [← EReal.coe_sub, ← EReal.coe_neg, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal,
      EReal.real_coe_toENNReal]
    rcases le_total 0 r with hr | hr <;> rcases le_total 0 m with hm0 | hm0
    · rw [ENNReal.ofReal_of_nonpos (by linarith : -r ≤ 0),
        ENNReal.ofReal_of_nonpos (by linarith : -m ≤ 0), add_zero, add_zero,
        ← ENNReal.ofReal_add (by linarith) hm0]
      congr 1; ring
    · rw [ENNReal.ofReal_of_nonpos (by linarith : -r ≤ 0), ENNReal.ofReal_of_nonpos hm0,
        add_zero, add_zero, ← ENNReal.ofReal_add hr (by linarith)]
      congr 1
    · have hr0 : r = 0 := by linarith
      have hm0' : m = 0 := by linarith
      simp [hr0, hm0']
    · rw [ENNReal.ofReal_of_nonpos hm0, ENNReal.ofReal_of_nonpos hr, add_zero, zero_add,
        ← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1; ring

private lemma ereal_coe_ennreal_eq_coe_toReal {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    (a : EReal) = ((a.toReal : ℝ) : EReal) := by
  conv_lhs => rw [← ENNReal.ofReal_toReal ha]
  rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]

/-- For a probability measure `P` and an `AEMeasurable` function `f : α → EReal` bounded below by
`m : ℝ`, `erealIntegral P f` shifts cleanly to a nonnegative Lebesgue integral plus `m`. -/
theorem erealIntegral_eq_add_lintegral_sub {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {f : α → EReal} (hf : AEMeasurable f P)
    {m : ℝ} (hm : ∀ z, (m : EReal) ≤ f z) :
    erealIntegral P f =
      ((∫⁻ z, (f z - (m : EReal)).toENNReal ∂P : ℝ≥0∞) : EReal) + (m : EReal) := by
  rw [erealIntegral_def]
  have hf_sub : AEMeasurable (fun z ↦ (f z - (m : EReal)).toENNReal) P :=
    (hf.sub_const (m : EReal)).ereal_toENNReal
  set A := ∫⁻ z, (f z - (m : EReal)).toENNReal ∂P
  set B := ∫⁻ z, (-f z).toENNReal ∂P
  set C := ∫⁻ z, (f z).toENNReal ∂P
  have hB_le : B ≤ ENNReal.ofReal (-m) := by
    calc B ≤ ∫⁻ _, ENNReal.ofReal (-m) ∂P := lintegral_mono fun z ↦ by
          have h1 : -f z ≤ ((-m : ℝ) : EReal) := by
            simpa [EReal.coe_neg] using EReal.neg_le_neg_iff.mpr (hm z)
          exact (EReal.toENNReal_le_toENNReal h1).trans (by simp)
      _ = ENNReal.ofReal (-m) := by simp
  have hB_ne : B ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hB_le
  have hEq : A + B + ENNReal.ofReal m = C + ENNReal.ofReal (-m) := by
    have hpt := lintegral_congr (μ := P) fun z ↦ ereal_sub_toENNReal_add_neg (hm z)
    rw [lintegral_add_right _ measurable_const, lintegral_add_left' hf_sub,
      lintegral_add_right _ measurable_const, lintegral_const, lintegral_const,
      measure_univ, mul_one, mul_one] at hpt
    exact hpt
  by_cases hA : A = ⊤
  · have hC : C = ⊤ := by
      have h1 : C + ENNReal.ofReal (-m) = ⊤ := by rw [← hEq, hA, top_add, top_add]
      exact (ENNReal.add_eq_top.mp h1).resolve_right ENNReal.ofReal_ne_top
    rw [hA, hC, EReal.coe_ennreal_top, EReal.top_add_coe, ereal_coe_ennreal_eq_coe_toReal hB_ne,
      EReal.top_sub_coe]
  · have hC_ne : C ≠ ⊤ := by
      intro hC
      have h1 : A + B + ENNReal.ofReal m = ⊤ := by rw [hEq, hC, top_add]
      rcases ENNReal.add_eq_top.mp h1 with hAB | hm_top
      · rcases ENNReal.add_eq_top.mp hAB with hA' | hB'
        · exact hA hA'
        · exact hB_ne hB'
      · exact ENNReal.ofReal_ne_top hm_top
    have hR : A.toReal + B.toReal + (ENNReal.ofReal m).toReal =
        C.toReal + (ENNReal.ofReal (-m)).toReal := by
      have h1 := congrArg ENNReal.toReal hEq
      rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hA, hB_ne⟩) ENNReal.ofReal_ne_top,
        ENNReal.toReal_add hA hB_ne, ENNReal.toReal_add hC_ne ENNReal.ofReal_ne_top] at h1
      exact h1
    have hm_split : (ENNReal.ofReal m).toReal - (ENNReal.ofReal (-m)).toReal = m := by
      rcases le_total 0 m with hm0 | hm0
      · rw [ENNReal.toReal_ofReal hm0, ENNReal.ofReal_of_nonpos (by linarith), ENNReal.toReal_zero,
          sub_zero]
      · rw [ENNReal.ofReal_of_nonpos hm0, ENNReal.toReal_zero,
          ENNReal.toReal_ofReal (by linarith : 0 ≤ -m)]
        ring
    rw [ereal_coe_ennreal_eq_coe_toReal hC_ne, ereal_coe_ennreal_eq_coe_toReal hB_ne,
      ereal_coe_ennreal_eq_coe_toReal hA, ← EReal.coe_sub, ← EReal.coe_add]
    congr 1; linarith

/-- If `f : α → EReal` is finite a.e. and its `.toReal` part is integrable, then `erealIntegral`
equals the Bochner integral cast to `EReal`. -/
theorem erealIntegral_of_integrable {α : Type*} [MeasurableSpace α] (P : Measure α)
    {f : α → EReal} (hbot : ∀ᵐ z ∂P, f z ≠ ⊥) (htop : ∀ᵐ z ∂P, f z ≠ ⊤)
    (hint : Integrable (fun z ↦ (f z).toReal) P) :
    erealIntegral P f = ((∫ z, (f z).toReal ∂P : ℝ) : EReal) := by
  rw [erealIntegral_def]
  have hpos_ae : (fun z ↦ (f z).toENNReal) =ᵐ[P] fun z ↦ ENNReal.ofReal (f z).toReal := by
    filter_upwards [hbot, htop] with z hb ht
    conv_lhs => rw [← EReal.coe_toReal ht hb]
    exact EReal.real_coe_toENNReal _
  have hneg_ae : (fun z ↦ (-f z).toENNReal) =ᵐ[P] fun z ↦ ENNReal.ofReal (-(f z).toReal) := by
    filter_upwards [hbot, htop] with z hb ht
    conv_lhs => rw [← EReal.coe_toReal ht hb]
    rw [← EReal.coe_neg]
    exact EReal.real_coe_toENNReal _
  rw [lintegral_congr_ae hpos_ae, lintegral_congr_ae hneg_ae]
  have hfin_pos : ∫⁻ z, ENNReal.ofReal (f z).toReal ∂P ≠ ⊤ := by
    refine ne_top_of_le_ne_top hint.hasFiniteIntegral.ne (lintegral_mono fun z ↦ ?_)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hfin_neg : ∫⁻ z, ENNReal.ofReal (-(f z).toReal) ∂P ≠ ⊤ := by
    refine ne_top_of_le_ne_top hint.hasFiniteIntegral.ne (lintegral_mono fun z ↦ ?_)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint, EReal.coe_sub,
    ereal_coe_ennreal_eq_coe_toReal hfin_pos, ereal_coe_ennreal_eq_coe_toReal hfin_neg]

/-- If a lower-bounded `AEMeasurable` function has `erealIntegral P f ≠ ⊤` on a probability space,
then `f` is finite a.e. and `z ↦ (f z).toReal` is integrable. -/
theorem integrable_of_erealIntegral_ne_top {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {f : α → EReal} (hf : AEMeasurable f P)
    {m : ℝ} (hm : ∀ z, (m : EReal) ≤ f z) (hne : erealIntegral P f ≠ ⊤) :
    (∀ᵐ z ∂P, f z ≠ ⊤) ∧ Integrable (fun z ↦ (f z).toReal) P := by
  rw [erealIntegral_eq_add_lintegral_sub P hf hm] at hne
  have hlt : ∫⁻ z, (f z - (m : EReal)).toENNReal ∂P < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    rw [htop, EReal.coe_ennreal_top, EReal.top_add_coe] at hne
    exact hne rfl
  have hf_sub : AEMeasurable (fun z ↦ (f z - (m : EReal)).toENNReal) P :=
    (hf.sub_const (m : EReal)).ereal_toENNReal
  have hae_top : ∀ᵐ z ∂P, f z ≠ ⊤ := by
    filter_upwards [ae_lt_top' hf_sub hlt.ne] with z hz htop
    rw [htop, EReal.top_sub_coe, EReal.toENNReal_top] at hz
    exact lt_irrefl ⊤ hz
  refine ⟨hae_top, hf.ereal_toReal.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hle : ∫⁻ z, ‖(f z).toReal‖ₑ ∂P ≤
      ∫⁻ z, ((f z - (m : EReal)).toENNReal + ENNReal.ofReal |m|) ∂P := by
    refine lintegral_mono_ae ?_
    filter_upwards [hae_top] with z hzt
    have hzb : f z ≠ ⊥ := fun h ↦ absurd (h ▸ hm z) (not_le_of_gt (EReal.bot_lt_coe m))
    have hmr : m ≤ (f z).toReal := by
      have := hm z; rwa [← EReal.coe_toReal hzt hzb, EReal.coe_le_coe_iff] at this
    have hsub : (f z - (m : EReal)).toENNReal = ENNReal.ofReal ((f z).toReal - m) := by
      conv_lhs => rw [← EReal.coe_toReal hzt hzb]
      rw [← EReal.coe_sub, EReal.real_coe_toENNReal]
    rw [hsub, ← ofReal_norm, ← ENNReal.ofReal_add (by linarith) (abs_nonneg m)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.norm_eq_abs]
    rcases le_total 0 (f z).toReal with h0 | h0 <;> rcases le_total 0 m with hm0 | hm0
    · rw [abs_of_nonneg h0, abs_of_nonneg hm0]; linarith
    · rw [abs_of_nonneg h0, abs_of_nonpos hm0]; linarith
    · rw [abs_of_nonpos h0, abs_of_nonneg hm0]; linarith
    · rw [abs_of_nonpos h0, abs_of_nonpos hm0]; linarith
  refine lt_of_le_of_lt hle ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  exact ENNReal.add_lt_top.mpr ⟨hlt, ENNReal.ofReal_lt_top⟩

/-- Whenever `rieszKernel s x ≠ ⊤`, it coincides with `(rieszKernelReal s x : EReal)`. -/
theorem rieszKernel_eq_coe_of_ne_top {d : ℕ} {s : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : rieszKernel s x ≠ ⊤) : rieszKernel s x = ((rieszKernelReal s x : ℝ) : EReal) := by
  by_cases h0 : x = 0
  · subst h0
    by_cases hs : s < 0
    · exact rieszKernel_of_neg hs 0
    · exact absurd (rieszKernel_zero_of_nonneg (not_lt.mp hs)) hx
  · exact rieszKernel_of_ne_zero s h0

/-- Continuity of `rieszKernel s : EuclideanSpace ℝ (Fin d) → EReal` for every `s : ℝ`. -/
theorem continuous_rieszKernel {d : ℕ} (s : ℝ) :
    Continuous (rieszKernel (d := d) s) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hs : s < 0
  · have heq : rieszKernel (d := d) s = fun y ↦ (((1 / s) * ‖y‖ ^ (-s) : ℝ) : EReal) := by
      funext y
      rw [rieszKernel_of_neg hs, rieszKernelReal_of_ne_zero hs.ne]
    rw [heq]
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / s) * ‖y‖ ^ (-s)) :=
      continuous_const.mul (continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith))
    exact (EReal.continuous_coe_iff.mpr hcont).continuousAt
  · have hs0 : 0 ≤ s := not_lt.mp hs
    by_cases hx : x = 0
    · subst hx
      rw [ContinuousAt, rieszKernel_zero_of_nonneg hs0, EReal.tendsto_nhds_top_iff_real]
      intro M
      rcases eq_or_lt_of_le hs0 with rfl | hpos
      · refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (Real.exp_pos (-M))) fun y hy ↦ ?_
        rw [Metric.mem_ball, dist_zero_right] at hy
        by_cases hy0 : y = 0
        · subst hy0; rw [rieszKernel_zero_of_nonneg le_rfl]; exact EReal.coe_lt_top M
        · rw [rieszKernel_of_ne_zero 0 hy0, rieszKernelReal_zero, EReal.coe_lt_coe_iff]
          have hlog : Real.log ‖y‖ < -M := by
            rw [← Real.log_exp (-M)]
            exact Real.log_lt_log (norm_pos_iff.mpr hy0) hy
          linarith
      · set K := max M 0 + 1
        have hK : 0 < K := by positivity
        have hδ : 0 < (s * K) ^ (-(1 / s)) := Real.rpow_pos_of_pos (mul_pos hpos hK) _
        refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) fun y hy ↦ ?_
        rw [Metric.mem_ball, dist_zero_right] at hy
        by_cases hy0 : y = 0
        · subst hy0; rw [rieszKernel_zero_of_nonneg hs0]; exact EReal.coe_lt_top M
        · rw [rieszKernel_of_ne_zero s hy0, rieszKernelReal_of_ne_zero hpos.ne',
            EReal.coe_lt_coe_iff]
          have hpow : (s * K) ^ (1 : ℝ) < ‖y‖ ^ (-s) := by
            have h1 : ((s * K) ^ (-(1 / s))) ^ (-s) < ‖y‖ ^ (-s) :=
              Real.rpow_lt_rpow_of_neg (norm_pos_iff.mpr hy0) hy (neg_lt_zero.mpr hpos)
            rw [← Real.rpow_mul (mul_pos hpos hK).le] at h1
            have hexp : -(1 / s) * -s = 1 := by field_simp [hpos.ne']
            rwa [hexp] at h1
          rw [Real.rpow_one] at hpow
          have hKM : M < K := lt_of_le_of_lt (le_max_left M 0) (lt_add_one _)
          have h2 : K < (1 / s) * ‖y‖ ^ (-s) := by
            rw [one_div, inv_mul_eq_div, lt_div_iff₀ hpos]; linarith
          exact hKM.trans h2
    · have hcont : ContinuousAt (fun y : EuclideanSpace ℝ (Fin d) ↦
          ((rieszKernelReal s y : ℝ) : EReal)) x := by
        refine (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.comp ?_
        rcases eq_or_lt_of_le hs0 with rfl | hpos
        · have heq : rieszKernelReal (d := d) 0 = fun y ↦ -Real.log ‖y‖ := by
            funext y; exact rieszKernelReal_zero y
          change ContinuousAt (rieszKernelReal 0) x
          rw [heq]
          exact ((Real.continuousAt_log (norm_ne_zero_iff.mpr hx)).comp
            continuous_norm.continuousAt).neg
        · have heq : rieszKernelReal (d := d) s = fun y ↦ (1 / s) * ‖y‖ ^ (-s) := by
            funext y; exact rieszKernelReal_of_ne_zero hpos.ne' y
          change ContinuousAt (rieszKernelReal s) x
          rw [heq]
          exact continuousAt_const.mul
            ((continuous_norm.continuousAt).rpow_const (Or.inl (norm_ne_zero_iff.mpr hx)))
      refine hcont.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      exact (rieszKernel_of_ne_zero s hy).symm

/-- Lower semicontinuity of `rieszKernel s`. -/
theorem lowerSemicontinuous_rieszKernel {d : ℕ} (s : ℝ) :
    LowerSemicontinuous (rieszKernel (d := d) s) :=
  (continuous_rieszKernel s).lowerSemicontinuous

/-- Measurability of `rieszKernel s`. -/
theorem measurable_rieszKernel {d : ℕ} (s : ℝ) : Measurable (rieszKernel (d := d) s) :=
  (lowerSemicontinuous_rieszKernel s).measurable

/-- Measurability of `rieszKernelReal s`. -/
theorem measurable_rieszKernelReal {d : ℕ} (s : ℝ) : Measurable (rieszKernelReal (d := d) s) := by
  by_cases hs : s = 0
  · subst hs
    have heq : rieszKernelReal (d := d) 0 = fun x ↦ -Real.log ‖x‖ := by
      funext x; exact rieszKernelReal_zero x
    rw [heq]; fun_prop
  · have heq : rieszKernelReal (d := d) s = fun x ↦ (1 / s) * ‖x‖ ^ (-s) := by
      funext x; exact rieszKernelReal_of_ne_zero hs x
    rw [heq]; fun_prop

/-- Lower semicontinuity of `quadPotential C`. -/
theorem lowerSemicontinuous_quadPotential {d : ℕ} (C : ℝ) :
    LowerSemicontinuous (quadPotential (d := d) C) := by
  have heq : quadPotential (d := d) C = fun x ↦ ((C * ‖x‖ ^ 2 : ℝ) : EReal) := by
    funext x; exact quadPotential_def C x
  rw [heq]
  exact (EReal.continuous_coe_iff.mpr (continuous_const.mul (continuous_norm.pow 2)))
    |>.lowerSemicontinuous

/-- Measurability of `quadPotential C`. -/
theorem measurable_quadPotential {d : ℕ} (C : ℝ) : Measurable (quadPotential (d := d) C) :=
  (lowerSemicontinuous_quadPotential C).measurable

private lemma norm_sub_sq_le_two_mul_add {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h1 : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
  have h2 : ‖x - y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (x - y), norm_nonneg x, norm_nonneg y]) h1
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

private lemma rpow_le_eps_mul_sq_add {p ε r : ℝ} (hp0 : 0 < p) (hp2 : p < 2) (hε : 0 < ε)
    (hr : 0 ≤ r) : r ^ p ≤ ε * r ^ 2 + (1 / ε) ^ (p / (2 - p)) := by
  set R := (1 / ε) ^ (1 / (2 - p))
  have hRpos : 0 < R := Real.rpow_pos_of_pos (div_pos one_pos hε) _
  have hRp : R ^ p = (1 / ε) ^ (p / (2 - p)) := by
    rw [← Real.rpow_mul (div_pos one_pos hε).le]; congr 1; ring
  have hR2p : R ^ (2 - p) = 1 / ε := by
    rw [← Real.rpow_mul (div_pos one_pos hε).le, one_div_mul_cancel (by linarith), Real.rpow_one]
  by_cases hle : r ≤ R
  · have h1 : r ^ p ≤ R ^ p := Real.rpow_le_rpow hr hle hp0.le
    rw [hRp] at h1
    nlinarith [sq_nonneg r]
  · have hlt : R < r := not_le.mp hle
    have h2 : r ^ p * R ^ (2 - p) ≤ r ^ p * r ^ (2 - p) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hRpos.le hlt.le (by linarith))
        (Real.rpow_nonneg hr p)
    rw [← Real.rpow_add (hRpos.trans hlt), show p + (2 - p) = (2 : ℝ) by ring,
      Real.rpow_two, hR2p, mul_one_div, div_le_iff₀ hε] at h2
    have h4 : 0 ≤ (1 / ε) ^ (p / (2 - p)) := Real.rpow_nonneg (div_pos one_pos hε).le _
    linarith

/-- For any `s > -2` and any `δ > 0`, the Riesz kernel satisfies the quadratic lower bound
`g_s(x - y) ≥ -δ (‖x‖^2 + ‖y‖^2) - M`. -/
theorem rieszKernel_lower_bound {d : ℕ} {s δ : ℝ} (hs : -2 < s) (hδ : 0 < δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
      ((-δ * (‖x‖ ^ 2 + ‖y‖ ^ 2) - M : ℝ) : EReal) ≤ rieszKernel s (x - y) := by
  by_cases hpos : 0 < s
  · refine ⟨0, le_rfl, fun x y ↦ ?_⟩
    by_cases hxy : x - y = 0
    · rw [hxy, rieszKernel_zero_of_nonneg hpos.le]; exact le_top
    · rw [rieszKernel_of_ne_zero s hxy, rieszKernelReal_of_ne_zero hpos.ne', EReal.coe_le_coe_iff]
      have h1 : 0 ≤ (1 / s) * ‖x - y‖ ^ (-s) := by positivity
      have h2 : -δ * (‖x‖ ^ 2 + ‖y‖ ^ 2) - 0 ≤ 0 := by nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]
      linarith
  · by_cases hs0 : s = 0
    · subst hs0
      refine ⟨max (-(1 + Real.log δ) / 2) 0, le_max_right _ _, fun x y ↦ ?_⟩
      by_cases hxy : x - y = 0
      · rw [hxy, rieszKernel_zero_of_nonneg le_rfl]; exact le_top
      · rw [rieszKernel_of_ne_zero 0 hxy, rieszKernelReal_zero, EReal.coe_le_coe_iff]
        have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr hxy
        have hlog_le : Real.log (δ * ‖x - y‖ ^ 2) ≤ δ * ‖x - y‖ ^ 2 - 1 :=
          Real.log_le_sub_one_of_pos (mul_pos hδ (sq_pos_of_pos hr))
        rw [Real.log_mul hδ.ne' (sq_pos_of_pos hr).ne', Real.log_pow] at hlog_le
        have hsq := norm_sub_sq_le_two_mul_add x y
        have hM : -(1 + Real.log δ) / 2 ≤ max (-(1 + Real.log δ) / 2) 0 := le_max_left _ _
        push_cast at hlog_le
        nlinarith
    · have hneg : s < 0 := lt_of_le_of_ne (not_lt.mp hpos) hs0
      set p := -s
      have hp0 : 0 < p := by linarith
      have hp2 : p < 2 := by linarith
      set ε := δ * p / 2
      have hε : 0 < ε := by positivity
      refine ⟨(1 / p) * (1 / ε) ^ (p / (2 - p)), by positivity, fun x y ↦ ?_⟩
      rw [rieszKernel_of_neg hneg, rieszKernelReal_of_ne_zero hneg.ne, EReal.coe_le_coe_iff]
      have hpow := rpow_le_eps_mul_sq_add hp0 hp2 hε (norm_nonneg (x - y))
      have hsq := norm_sub_sq_le_two_mul_add x y
      have hinv : 1 / s = -(1 / p) := by simp only [p]; field_simp [hneg.ne]
      rw [hinv]
      have hmul : (1 / p) * ‖x - y‖ ^ p ≤
          (1 / p) * (ε * ‖x - y‖ ^ 2 + (1 / ε) ^ (p / (2 - p))) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      have hεp : (1 / p) * ε = δ / 2 := by simp only [ε]; field_simp [hp0.ne']
      nlinarith

/-- Quadratic coercivity of the symmetrized Riesz energy kernel `K_V(x, y)` whenever `s > -2` and
`V(x) ≥ C ‖x‖^2` (`C > 0`). -/
theorem rieszKernel_add_potential_coercive {d : ℕ} {s C : ℝ} (hs : -2 < s) (hC : 0 < C)
    {V : EuclideanSpace ℝ (Fin d) → EReal} (hV : ∀ x, quadPotential C x ≤ V x) :
    ∃ c₁ > 0, ∃ c₂ : ℝ, 0 ≤ c₂ ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
      ((c₁ * (‖x‖ ^ 2 + ‖y‖ ^ 2) - c₂ : ℝ) : EReal) ≤
        rieszKernel s (x - y) + ((1 / 2 : ℝ) : EReal) * (V x + V y) := by
  obtain ⟨M, hM0, hM⟩ := rieszKernel_lower_bound (d := d) hs (show 0 < C / 4 by linarith)
  refine ⟨C / 4, by linarith, M, hM0, fun x y ↦ ?_⟩
  have hVx : ((C * ‖x‖ ^ 2 : ℝ) : EReal) ≤ V x := by simpa [quadPotential_def] using hV x
  have hVy : ((C * ‖y‖ ^ 2 : ℝ) : EReal) ≤ V y := by simpa [quadPotential_def] using hV y
  have hVsum : (((C / 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) : ℝ) : EReal) ≤
      ((1 / 2 : ℝ) : EReal) * (V x + V y) := by
    have h1 : ((C * ‖x‖ ^ 2 + C * ‖y‖ ^ 2 : ℝ) : EReal) ≤ V x + V y := by
      rw [EReal.coe_add]; exact add_le_add hVx hVy
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : EReal) ≤ ((1 / 2 : ℝ) : EReal) by norm_num)
    refine le_trans ?_ h2
    rw [← EReal.coe_mul]
    exact EReal.coe_le_coe_iff.mpr (by ring_nf; rfl)
  refine le_trans ?_ (add_le_add (hM x y) hVsum)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  ring_nf; rfl

/-- Measurability of the symmetrized Riesz energy integrand `K_V`. -/
theorem measurable_symmKernel {d : ℕ} (s : ℝ)
    {V : EuclideanSpace ℝ (Fin d) → EReal} (hV : Measurable V) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      rieszKernel s (p.1 - p.2) + ((1 / 2 : ℝ) : EReal) * (V p.1 + V p.2)) :=
  ((measurable_rieszKernel s).comp (measurable_fst.sub measurable_snd)).add
    (measurable_const.mul ((hV.comp measurable_fst).add (hV.comp measurable_snd)))

private lemma rieszEnergy_finite_properties {d : ℕ} {s C : ℝ} (hs : -2 < s) (hC : 0 < C)
    {V : EuclideanSpace ℝ (Fin d) → EReal} (hV_meas : Measurable V)
    (hV : ∀ x, quadPotential C x ≤ V x)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hfin : rieszEnergy s V μ ≠ ⊤) :
    Integrable (fun x ↦ ‖x‖ ^ 2) μ ∧
      μ {x | V x = ⊤} = 0 ∧
      Integrable (fun x ↦ (V x).toReal) μ ∧
      (∀ᵐ p ∂(μ.prod μ), rieszKernel s (p.1 - p.2) ≠ ⊤) ∧
      Integrable (fun p ↦ rieszKernelReal s (p.1 - p.2)) (μ.prod μ) ∧
      rieszEnergy s V μ =
        ((∫ p, rieszKernelReal s (p.1 - p.2) ∂(μ.prod μ) + ∫ x, (V x).toReal ∂μ : ℝ) : EReal) := by
  obtain ⟨c₁, hc₁, c₂, _, hcoerc⟩ := rieszKernel_add_potential_coercive hs hC hV
  let K : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EReal :=
    fun p ↦ rieszKernel s (p.1 - p.2) + ((1 / 2 : ℝ) : EReal) * (V p.1 + V p.2)
  have hK_meas : Measurable K := measurable_symmKernel s hV_meas
  have hK_lb : ∀ p, ((-c₂ : ℝ) : EReal) ≤ K p := fun p ↦ by
    refine le_trans ?_ (hcoerc p.1 p.2)
    rw [EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]
  have hK_ne : erealIntegral (μ.prod μ) K ≠ ⊤ := by rwa [← rieszEnergy_def]
  obtain ⟨hK_top, hK_int⟩ := integrable_of_erealIntegral_ne_top (μ.prod μ) hK_meas.aemeasurable
    hK_lb hK_ne
  have hV_nonneg : ∀ x, (0 : EReal) ≤ V x := fun x ↦ by
    refine le_trans ?_ (hV x)
    rw [quadPotential_def, ← EReal.coe_zero, EReal.coe_le_coe_iff]; positivity
  have hV_ne_bot : ∀ x, V x ≠ ⊥ := fun x h ↦
    absurd (h ▸ hV_nonneg x) (not_le_of_gt (EReal.bot_lt_coe 0))
  have hK_parts : ∀ᵐ p ∂(μ.prod μ),
      rieszKernel s (p.1 - p.2) ≠ ⊤ ∧ V p.1 ≠ ⊤ ∧ V p.2 ≠ ⊤ := by
    filter_upwards [hK_top] with p hp
    have hVsum_nb : ((1 / 2 : ℝ) : EReal) * (V p.1 + V p.2) ≠ ⊥ := by
      have hnn : (0 : EReal) ≤ ((1 / 2 : ℝ) : EReal) * (V p.1 + V p.2) :=
        mul_nonneg (by norm_num) (add_nonneg (hV_nonneg p.1) (hV_nonneg p.2))
      intro hbot; exact absurd (hbot ▸ hnn) (not_le_of_gt (EReal.bot_lt_coe 0))
    have hhalf_pos : (0 : EReal) < ((1 / 2 : ℝ) : EReal) := by norm_num
    have h1 : rieszKernel s (p.1 - p.2) ≠ ⊤ := by
      intro htop; apply hp
      change rieszKernel s (p.1 - p.2) + ((1 / 2 : ℝ) : EReal) * (V p.1 + V p.2) = ⊤
      rw [htop, EReal.top_add_of_ne_bot hVsum_nb]
    have h2 : V p.1 ≠ ⊤ := by
      intro htop; apply hp
      change rieszKernel s (p.1 - p.2) + ((1 / 2 : ℝ) : EReal) * (V p.1 + V p.2) = ⊤
      rw [htop, EReal.top_add_of_ne_bot (hV_ne_bot p.2), EReal.mul_top_of_pos hhalf_pos,
        EReal.add_top_of_ne_bot (rieszKernel_ne_bot _ _)]
    have h3 : V p.2 ≠ ⊤ := by
      intro htop; apply hp
      change rieszKernel s (p.1 - p.2) + ((1 / 2 : ℝ) : EReal) * (V p.1 + V p.2) = ⊤
      rw [htop, EReal.add_top_of_ne_bot (hV_ne_bot p.1), EReal.mul_top_of_pos hhalf_pos,
        EReal.add_top_of_ne_bot (rieszKernel_ne_bot _ _)]
    exact ⟨h1, h2, h3⟩
  have hV_ae_top : ∀ᵐ x ∂μ, V x ≠ ⊤ := by
    have hprod := Measure.ae_ae_of_ae_prod (hK_parts.mono fun _ h ↦ h.2.1)
    filter_upwards [hprod] with x hx
    exact hx.exists.choose_spec
  have hV_null : μ {x | V x = ⊤} = 0 := by
    rw [ae_iff] at hV_ae_top
    simpa only [Classical.not_not] using hV_ae_top
  have hnorm_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) (μ.prod μ) := by
    refine Integrable.mono' ((hK_int.add (integrable_const c₂)).div_const c₁) (by fun_prop) ?_
    filter_upwards [hK_top] with p hpt
    have hpb : K p ≠ ⊥ := fun h ↦ absurd (h ▸ hK_lb p) (not_le_of_gt (EReal.bot_lt_coe (-c₂)))
    have hle : c₁ * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) - c₂ ≤ (K p).toReal := by
      have h1 : ((c₁ * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) - c₂ : ℝ) : EReal) ≤ K p := hcoerc p.1 p.2
      rwa [← EReal.coe_toReal hpt hpb, EReal.coe_le_coe_iff] at h1
    rw [Real.norm_of_nonneg (by positivity), le_div_iff₀ hc₁]
    dsimp only [Pi.add_apply]; linarith
  have hnorm_int : Integrable (fun x ↦ ‖x‖ ^ 2) μ := by
    have h1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖p.1‖ ^ 2) (μ.prod μ) :=
      hnorm_prod.mono' (by fun_prop) (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; linarith [sq_nonneg ‖p.2‖])
    exact h1.prod_left_ae.exists.choose_spec
  have hK_toReal_ae : ∀ᵐ p ∂(μ.prod μ),
      (K p).toReal =
        rieszKernelReal s (p.1 - p.2) + (1 / 2) * ((V p.1).toReal + (V p.2).toReal) := by
    filter_upwards [hK_parts] with p ⟨hk, hv1, hv2⟩
    have hKeq : K p = ((rieszKernelReal s (p.1 - p.2) +
        (1 / 2) * ((V p.1).toReal + (V p.2).toReal) : ℝ) : EReal) := by
      change rieszKernel s (p.1 - p.2) + ((1 / 2 : ℝ) : EReal) * (V p.1 + V p.2) = _
      conv_lhs =>
        rw [rieszKernel_eq_coe_of_ne_top hk, ← EReal.coe_toReal hv1 (hV_ne_bot p.1),
          ← EReal.coe_toReal hv2 (hV_ne_bot p.2), ← EReal.coe_add, ← EReal.coe_mul,
          ← EReal.coe_add]
    rw [hKeq, EReal.toReal_coe]
  obtain ⟨M, _, hM⟩ := rieszKernel_lower_bound (d := d) hs one_pos
  have hV_prod_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (V p.1).toReal) (μ.prod μ) := by
    have hdom := ((hK_int.add hnorm_prod).add (integrable_const M)).const_mul 2
    refine hdom.mono' ((hV_meas.ereal_toReal.comp measurable_fst).aestronglyMeasurable) ?_
    filter_upwards [hK_parts, hK_toReal_ae] with p ⟨hk, _, _⟩ hKeq
    have hV1nn : 0 ≤ (V p.1).toReal := EReal.toReal_nonneg (hV_nonneg p.1)
    have hV2nn : 0 ≤ (V p.2).toReal := EReal.toReal_nonneg (hV_nonneg p.2)
    have hklb : -(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) - M ≤ rieszKernelReal s (p.1 - p.2) := by
      have := hM p.1 p.2
      rw [rieszKernel_eq_coe_of_ne_top hk, EReal.coe_le_coe_iff] at this
      linarith
    rw [Real.norm_of_nonneg hV1nn]
    dsimp only [Pi.add_apply]; linarith
  have hV_int : Integrable (fun x ↦ (V x).toReal) μ := hV_prod_int.prod_left_ae.exists.choose_spec
  have hV_prod2_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (V p.2).toReal) (μ.prod μ) :=
    hV_int.comp_snd μ
  have hV_half_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * ((V p.1).toReal + (V p.2).toReal)) (μ.prod μ) :=
    (hV_prod_int.add hV_prod2_int).const_mul (1 / 2)
  have hg_int : Integrable (fun p ↦ rieszKernelReal s (p.1 - p.2)) (μ.prod μ) := by
    refine (hK_int.sub hV_half_int).congr ?_
    filter_upwards [hK_toReal_ae] with p hp
    dsimp only [Pi.sub_apply]; linarith
  have henergy : rieszEnergy s V μ =
      ((∫ p, rieszKernelReal s (p.1 - p.2) ∂(μ.prod μ) + ∫ x, (V x).toReal ∂μ : ℝ) : EReal) := by
    rw [rieszEnergy_def,
      erealIntegral_of_integrable (μ.prod μ)
        (ae_of_all _ fun p h ↦ absurd (h ▸ hK_lb p) (not_le_of_gt (EReal.bot_lt_coe (-c₂))))
        hK_top hK_int]
    congr 1
    rw [integral_congr_ae hK_toReal_ae, integral_add hg_int hV_half_int,
      integral_const_mul, integral_add hV_prod_int hV_prod2_int,
      integral_prod _ hV_prod_int, integral_prod _ hV_prod2_int]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  exact ⟨hnorm_int, hV_null, hV_int, hK_parts.mono fun _ h ↦ h.1, hg_int, henergy⟩

/-- Any probability measure with finite Riesz energy under a quadratically coercive potential has
finite second moment. -/
theorem integrable_norm_sq_of_rieszEnergy_ne_top {d : ℕ} {s C : ℝ} (hs : -2 < s) (hC : 0 < C)
    {V : EuclideanSpace ℝ (Fin d) → EReal} (hV_meas : Measurable V)
    (hV : ∀ x, quadPotential C x ≤ V x)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hfin : rieszEnergy s V μ ≠ ⊤) : Integrable (fun x ↦ ‖x‖ ^ 2) μ :=
  (rieszEnergy_finite_properties hs hC hV_meas hV hfin).1

/-- Any probability measure with finite Riesz energy puts zero mass on `{V = ⊤}`. -/
theorem measure_potential_eq_top_of_rieszEnergy_ne_top {d : ℕ} {s C : ℝ} (hs : -2 < s) (hC : 0 < C)
    {V : EuclideanSpace ℝ (Fin d) → EReal} (hV_meas : Measurable V)
    (hV : ∀ x, quadPotential C x ≤ V x)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hfin : rieszEnergy s V μ ≠ ⊤) : μ {x | V x = ⊤} = 0 :=
  (rieszEnergy_finite_properties hs hC hV_meas hV hfin).2.1

/-- Any probability measure with finite Riesz energy has integrable external potential
`x ↦ (V x).toReal`. -/
theorem integrable_potential_toReal_of_rieszEnergy_ne_top {d : ℕ} {s C : ℝ} (hs : -2 < s)
    (hC : 0 < C) {V : EuclideanSpace ℝ (Fin d) → EReal} (hV_meas : Measurable V)
    (hV : ∀ x, quadPotential C x ≤ V x)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hfin : rieszEnergy s V μ ≠ ⊤) : Integrable (fun x ↦ (V x).toReal) μ :=
  (rieszEnergy_finite_properties hs hC hV_meas hV hfin).2.2.1

/-- Any probability measure with finite Riesz energy has `rieszKernel s (p.1 - p.2) ≠ ⊤` a.e. on
`μ × μ`. -/
theorem ae_rieszKernel_ne_top_self_of_rieszEnergy_ne_top {d : ℕ} {s C : ℝ} (hs : -2 < s)
    (hC : 0 < C) {V : EuclideanSpace ℝ (Fin d) → EReal} (hV_meas : Measurable V)
    (hV : ∀ x, quadPotential C x ≤ V x)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hfin : rieszEnergy s V μ ≠ ⊤) :
    ∀ᵐ p ∂(μ.prod μ), rieszKernel s (p.1 - p.2) ≠ ⊤ :=
  (rieszEnergy_finite_properties hs hC hV_meas hV hfin).2.2.2.1

/-- Any probability measure with finite Riesz energy has integrable Riesz interaction kernel on
`μ × μ`. -/
theorem integrable_rieszKernelReal_self_of_rieszEnergy_ne_top {d : ℕ} {s C : ℝ} (hs : -2 < s)
    (hC : 0 < C) {V : EuclideanSpace ℝ (Fin d) → EReal} (hV_meas : Measurable V)
    (hV : ∀ x, quadPotential C x ≤ V x)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hfin : rieszEnergy s V μ ≠ ⊤) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      rieszKernelReal s (p.1 - p.2)) (μ.prod μ) :=
  (rieszEnergy_finite_properties hs hC hV_meas hV hfin).2.2.2.2.1

/-- Splitting of finite Riesz energy `I_V[μ]` into the Bochner double interaction integral plus the
external potential integral. -/
theorem rieszEnergy_eq_coe_integral_add {d : ℕ} {s C : ℝ} (hs : -2 < s) (hC : 0 < C)
    {V : EuclideanSpace ℝ (Fin d) → EReal} (hV_meas : Measurable V)
    (hV : ∀ x, quadPotential C x ≤ V x)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hfin : rieszEnergy s V μ ≠ ⊤) :
    rieszEnergy s V μ =
      ((∫ p, rieszKernelReal s (p.1 - p.2) ∂(μ.prod μ) + ∫ x, (V x).toReal ∂μ : ℝ) : EReal) :=
  (rieszEnergy_finite_properties hs hC hV_meas hV hfin).2.2.2.2.2

theorem rieszEnergy_ball_ne_top {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : s < d)
    {V : EuclideanSpace ℝ (Fin d) → EReal}
    {x₀ : EuclideanSpace ℝ (Fin d)} {δ M_V : ℝ} (hδ : 0 < δ)
    (hV_ub : ∀ x ∈ Metric.ball x₀ δ, V x ≤ (M_V : EReal)) :
    let μ := (volume (Metric.ball x₀ δ))⁻¹ • volume.restrict (Metric.ball x₀ δ)
    IsProbabilityMeasure μ ∧ rieszEnergy s V μ ≠ ⊤ := by
  intro μ
  have hvol_pos : 0 < volume (Metric.ball x₀ δ) := measure_ball_pos volume x₀ hδ
  have hvol_ne_top : volume (Metric.ball x₀ δ) ≠ ⊤ := measure_ball_lt_top.ne
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp [μ, ENNReal.inv_mul_cancel hvol_pos.ne' hvol_ne_top]
  refine ⟨hprob, ?_⟩
  rw [rieszEnergy_def, erealIntegral_def]
  have hne_top_pos : ∫⁻ p, (rieszKernel s (p.1 - p.2) +
      ((1 / 2 : ℝ) : EReal) * (V p.1 + V p.2)).toENNReal ∂(μ.prod μ) ≠ ⊤ := by
    have hker_int : ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (2 * δ),
        (rieszKernel s z).toENNReal ∂volume < ⊤ := by
      have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
        have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
        infer_instance
      have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d :=
        finrank_euclideanSpace_fin
      by_cases hneg : s < 0
      · have h0 : ∀ z, (rieszKernel (d := d) s z).toENNReal = 0 := fun z ↦ by
          rw [rieszKernel_of_neg hneg, rieszKernelReal_of_ne_zero hneg.ne, EReal.real_coe_toENNReal]
          exact ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
            (div_nonpos_of_nonneg_of_nonpos zero_le_one hneg.le)
            (Real.rpow_nonneg (norm_nonneg z) _))
        simp [h0]
      · have hs0 : 0 ≤ s := not_lt.mp hneg
        have hdom_rpow : ∀ {α : ℝ}, 0 < α → α < d →
            IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (-α))
              (Metric.ball 0 (2 * δ)) volume := fun {α} hα0 hαd ↦ by
          apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := α) (by simpa only [hfinrank] using hd)
          · simpa only [hfinrank] using hαd
          · exact ae_of_all _ fun z ↦ by simp [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          · exact (continuous_norm.measurable.pow_const _).aestronglyMeasurable
        rcases eq_or_lt_of_le hs0 with rfl | hpos
        · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
          have hint := hdom_rpow (α := 1 / 2) (by norm_num) (by linarith)
          refine lt_of_le_of_lt (lintegral_mono_ae ?_) (hint.const_mul 2).hasFiniteIntegral
          have h0_null : volume ({(0 : EuclideanSpace ℝ (Fin d))} : Set _) = 0 :=
            measure_singleton 0
          filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp h0_null)] with z hz
          have hz0 : z ≠ 0 := hz
          rw [rieszKernel_of_ne_zero 0 hz0, rieszKernelReal_zero, EReal.real_coe_toENNReal,
            ← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz0
          have hlog : -Real.log ‖z‖ ≤ 2 * ‖z‖ ^ (-(1 / 2 : ℝ)) := by
            have h1 : Real.log (‖z‖ ^ (-(1 / 2 : ℝ))) ≤ ‖z‖ ^ (-(1 / 2 : ℝ)) :=
              (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hr _)).trans (by linarith)
            rw [Real.log_rpow hr] at h1
            linarith
          exact hlog.trans (le_abs_self _)
        · have hint := hdom_rpow hpos hs
          refine lt_of_le_of_lt (lintegral_mono_ae ?_)
            (hint.const_mul (1 / s)).hasFiniteIntegral
          have h0_null : volume ({(0 : EuclideanSpace ℝ (Fin d))} : Set _) = 0 :=
            measure_singleton 0
          filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp h0_null)] with z hz
          have hz0 : z ≠ 0 := hz
          rw [rieszKernel_of_ne_zero s hz0, rieszKernelReal_of_ne_zero hpos.ne',
            EReal.real_coe_toENNReal, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    have hpt : ∀ p ∈ Metric.ball x₀ δ ×ˢ Metric.ball x₀ δ,
        (rieszKernel s (p.1 - p.2) + ((1 / 2 : ℝ) : EReal) * (V p.1 + V p.2)).toENNReal ≤
          (rieszKernel s (p.1 - p.2)).toENNReal + ENNReal.ofReal (max M_V 0) := by
      intro p ⟨hp1, hp2⟩
      have h1 : ((1 / 2 : ℝ) : EReal) * (V p.1 + V p.2) ≤ ((max M_V 0 : ℝ) : EReal) := by
        have hs1 : V p.1 + V p.2 ≤ ((max M_V 0 + max M_V 0 : ℝ) : EReal) := by
          rw [EReal.coe_add]
          exact add_le_add
            ((hV_ub p.1 hp1).trans (EReal.coe_le_coe_iff.mpr (le_max_left _ _)))
            ((hV_ub p.2 hp2).trans (EReal.coe_le_coe_iff.mpr (le_max_left _ _)))
        have h2 := mul_le_mul_of_nonneg_left hs1
          (show (0 : EReal) ≤ ((1 / 2 : ℝ) : EReal) by norm_num)
        refine h2.trans ?_
        rw [← EReal.coe_mul, EReal.coe_le_coe_iff]; ring_nf; rfl
      refine (EReal.toENNReal_le_toENNReal (add_le_add_right h1 _)).trans ?_
      induction hkx : rieszKernel s (p.1 - p.2) using EReal.rec with
      | bot => exact absurd hkx (rieszKernel_ne_bot _ _)
      | top => simp
      | coe r =>
        rw [← EReal.coe_add, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal]
        exact ENNReal.ofReal_add_le
    have hmem : ∀ᵐ x ∂μ, x ∈ Metric.ball x₀ δ := by
      rw [ae_iff]
      change μ (Metric.ball x₀ δ)ᶜ = 0
      simp only [μ, smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_ball.compl,
        compl_inter_self, measure_empty, mul_zero]
    have hprod_ae : ∀ᵐ p ∂(μ.prod μ), p ∈ Metric.ball x₀ δ ×ˢ Metric.ball x₀ δ :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_ball.prod measurableSet_ball)).mpr
        (by filter_upwards [hmem] with x hx; filter_upwards [hmem] with y hy; exact ⟨hx, hy⟩)
    refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae (hprod_ae.mono hpt))
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    refine ENNReal.add_ne_top.mpr ⟨?_, ENNReal.ofReal_ne_top⟩
    have hm_ker : AEMeasurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (rieszKernel s (p.1 - p.2)).toENNReal) (μ.prod μ) :=
      ((measurable_rieszKernel s).comp (measurable_fst.sub measurable_snd)).ereal_toENNReal
        |>.aemeasurable
    rw [lintegral_prod _ hm_ker]
    have hinner : ∀ x ∈ Metric.ball x₀ δ,
        ∫⁻ y, (rieszKernel s (x - y)).toENNReal ∂μ ≤
          (volume (Metric.ball x₀ δ))⁻¹ *
            ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (2 * δ),
              (rieszKernel s z).toENNReal ∂volume := by
      intro x hx
      rw [lintegral_smul_measure, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      have hsub : Metric.ball x₀ δ ⊆ Metric.ball x (2 * δ) := fun y hy ↦ by
        rw [Metric.mem_ball] at hx hy ⊢
        calc dist y x ≤ dist y x₀ + dist x₀ x := dist_triangle y x₀ x
          _ = dist y x₀ + dist x x₀ := by rw [dist_comm x₀ x]
          _ < δ + δ := add_lt_add hy hx
          _ = 2 * δ := by ring
      calc ∫⁻ y in Metric.ball x₀ δ, (rieszKernel s (x - y)).toENNReal ∂volume
          ≤ ∫⁻ y in Metric.ball x (2 * δ), (rieszKernel s (x - y)).toENNReal ∂volume :=
            lintegral_mono_set hsub
        _ = ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (2 * δ),
              (rieszKernel s z).toENNReal ∂volume := by
            have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) ↦ x - y)
                volume volume := Measure.measurePreserving_sub_left volume x
            have hpre : (fun y ↦ x - y) ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (2 * δ) =
                Metric.ball x (2 * δ) := by
              ext y; simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
            rw [← hpre]
            exact hmp.setLIntegral_comp_preimage_emb
              (Homeomorph.subLeft x).measurableEmbedding
              (fun z ↦ (rieszKernel s z).toENNReal) (Metric.ball 0 (2 * δ))
    have hbound := lintegral_mono_ae (hmem.mono hinner)
    rw [lintegral_const, measure_univ, mul_one] at hbound
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hvol_pos.ne') hker_int.ne) hbound
  intro htop
  cases hb : ∫⁻ x, (-(rieszKernel s (x.1 - x.2) +
      ((1 / 2 : ℝ) : EReal) * (V x.1 + V x.2))).toENNReal ∂(μ.prod μ) with
  | top =>
    rw [ereal_coe_ennreal_eq_coe_toReal hne_top_pos, hb, EReal.coe_ennreal_top,
      sub_eq_add_neg, EReal.neg_top, EReal.add_bot] at htop
    exact bot_ne_top htop
  | coe r =>
    rw [ereal_coe_ennreal_eq_coe_toReal hne_top_pos, hb,
      ereal_coe_ennreal_eq_coe_toReal ENNReal.coe_ne_top, ← EReal.coe_sub] at htop
    exact EReal.coe_ne_top _ htop
end Papers.arxiv_2608_11813
end
