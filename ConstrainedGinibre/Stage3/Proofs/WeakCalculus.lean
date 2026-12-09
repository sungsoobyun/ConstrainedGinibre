module

public import ConstrainedGinibre.Stage3.Definitions
public import ConstrainedGinibre.Stage3.Proofs.Field
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Tactic

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage3.Proofs.WeakCalculus

instance areaHaar : normalisedArea.IsAddHaarMeasure :=
  Measure.IsAddHaarMeasure.smul _ (by positivity) ENNReal.ofReal_ne_top

theorem dbar_integrable {u : ℂ → ℂ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    Integrable (dbar u) normalisedArea := by
  have h (v : ℂ) : Integrable (fun z => fderiv ℝ u z v) normalisedArea :=
    ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)
  exact ((h 1).add ((h Complex.I).const_mul Complex.I)).div_const 2

theorem dbar_integral_zero {u : ℂ → ℂ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    ∫ z, dbar u z ∂normalisedArea = 0 := by
  have h (v : ℂ) : Integrable (fun z => fderiv ℝ u z v) normalisedArea :=
    ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)
  have hz (v : ℂ) : ∫ z, fderiv ℝ u z v ∂normalisedArea = 0 := by
    have A := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := normalisedArea)
      (f := fun _ : ℂ => (1:ℂ)) (g := u) (v := v)
      (by simp) (by simpa using h v) (by simpa using hu.continuous.integrable_of_hasCompactSupport hc)
      (by intros; fun_prop) (fun z _ => hu.differentiable (by norm_num) z)
    simpa using A
  unfold dbar
  rw [integral_div, integral_add (h 1) ((h Complex.I).const_mul _), integral_const_mul, hz, hz]
  simp

theorem weak_classical {Ω : Set ℂ} {f g : ℂ → ℂ} (ho : IsOpen Ω) (hf : Continuous f)
    (hs : ∀ z ∈ Ω, ContDiffAt ℝ 1 f z) (hg : LocallyIntegrableOn g Ω normalisedArea)
    (hd : ∀ z ∈ Ω, dbar f z = g z) : HasWeakDbarOn f g Ω := by
  refine ⟨hf.continuousOn.locallyIntegrableOn ho.measurableSet, hg, ?_⟩
  intro φ hφ hc ht
  let u := fun z => f z * φ z
  have hh : ContDiff ℝ 1 u := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ tsupport φ
    · exact (hs z (ht hz)).mul (hφ.of_le (by simp)).contDiffAt
    · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
      simp [u,hy]
  have hcu : HasCompactSupport u := hc.mul_left
  have hdφ : Continuous (dbar φ) := by
    have h := hφ.continuous_fderiv (by simp)
    unfold dbar
    exact ((h.clm_apply continuous_const).add (continuous_const.mul (h.clm_apply continuous_const))).div_const _
  have hφ0 (x : ℂ) (hx : x ∉ tsupport φ) : dbar φ x = 0 := by
    simp [dbar, fderiv_of_notMem_tsupport ℝ hx]
  have hcs : HasCompactSupport (dbar φ) := HasCompactSupport.intro hc hφ0
  have hA : Integrable (fun z => f z * dbar φ z) normalisedArea :=
    (hf.mul hdφ).integrable_of_hasCompactSupport hcs.mul_left
  have hp (z : ℂ) : dbar u z = f z * dbar φ z + g z * φ z := by
    by_cases hz : z ∈ tsupport φ
    · rw [← hd z (ht hz)]
      have h1 := (hs z (ht hz)).differentiableAt one_ne_zero
      have h2 := hφ.differentiable (by simp) z
      simp [dbar,u,fderiv_fun_mul h1 h2]
      <;> ring
    · have he : u =ᶠ[𝓝 z] (fun _ => 0) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
        simp [u,hy]
      simp [hφ0 z hz, (notMem_tsupport_iff_eventuallyEq.mp hz).eq_of_nhds, dbar,he.fderiv_eq,
        fderiv_of_notMem_tsupport ℝ hz]
  have hB : Integrable (fun z => g z * φ z) normalisedArea := by
    apply ((dbar_integrable hh hcu).sub hA).congr
    exact ae_of_all _ fun z => by change dbar u z - _ = _; rw [hp]; ring
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by rw [hφ0 z (mt (@ht z) hz),mul_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by rw [(notMem_tsupport_iff_eventuallyEq.mp (mt (@ht z) hz)).eq_of_nhds]; exact mul_zero _)]
  apply eq_neg_of_add_eq_zero_left
  rw [← integral_add hA hB]
  simpa only [← hp] using dbar_integral_zero hh hcu

theorem holomorphic_dbar {f : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ f z) : dbar f z = 0 := by
  have hd := (h.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
  simp [dbar,hd, ← mul_assoc]

theorem test_integrable {f φ : ℂ → ℂ} (hf : Continuous f)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    Integrable (fun z => f z * dbar φ z) normalisedArea := by
  have h := hφ.continuous_fderiv one_ne_zero
  have hd : Continuous (dbar φ) :=
    ((h.clm_apply continuous_const).add (continuous_const.mul (h.clm_apply continuous_const))).div_const _
  have hs : HasCompactSupport (dbar φ) := HasCompactSupport.intro hc (fun z hz => by
    simp [dbar,fderiv_of_notMem_tsupport ℝ hz])
  exact (hf.mul hd).integrable_of_hasCompactSupport hs.mul_left

theorem weak_difference {Ω : Set ℂ} {f g ρ : ℂ → ℂ} (ho : IsOpen Ω) (hf : Continuous f)
    (hg : Continuous g) (h1 : HasWeakDbarOn f ρ Ω) (h2 : HasWeakDbarOn g ρ univ) :
    HasWeakDbarOn (fun z => f z - g z) (fun _ => 0) Ω := by
  refine ⟨(hf.sub hg).continuousOn.locallyIntegrableOn ho.measurableSet, locallyIntegrableOn_zero, ?_⟩
  intro φ hφ hc ht
  have A := h1.2.2 φ hφ hc ht
  have B := h2.2.2 φ hφ hc (subset_univ _)
  simp only [Measure.restrict_univ] at B
  have eqD (z : ℂ) (hz : z ∉ Ω) : dbar φ z = 0 := by
    simp [dbar, fderiv_of_notMem_tsupport ℝ (mt (@ht z) hz)]
  have eqφ (z : ℂ) (hz : z ∉ Ω) : φ z = 0 := (notMem_tsupport_iff_eventuallyEq.mp (mt (@ht z) hz)).eq_of_nhds
  have C : (∫ z in Ω, g z * dbar φ z ∂normalisedArea) = -(∫ z in Ω, ρ z * φ z ∂normalisedArea) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by rw [eqD z hz, mul_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by rw [eqφ z hz,mul_zero])]
    exact B
  simp only [sub_mul, zero_mul, integral_zero, neg_zero]
  rw [integral_sub (test_integrable hf (hφ.of_le (by simp)) hc).integrableOn
    (test_integrable hg (hφ.of_le (by simp)) hc).integrableOn,A,C,sub_self]


end ConstrainedGinibre.Stage3.Proofs.WeakCalculus
end
