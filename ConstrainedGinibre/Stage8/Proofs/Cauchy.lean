module

public import ConstrainedGinibre.Stage8.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage8.Proofs.Geometry

/-! Stage 8. Cauchy. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre.Stage8.Proofs.Cauchy

open Geometry

def raw (t : Time) : Measure ℂ := normalisedArea.restrict (closedAxisEllipse 0 (A t) (B t))
abbrev scale (t : Time) := (A t * B t)⁻¹
abbrev centre (t : Time) (a : ℝ) : ℂ := (C t a : ℂ)
abbrev mid (t : Time) := (A t+B t)/2
abbrev dif (t : Time) := (A t-B t)/2

theorem shifted (t : Time) (a : ℝ) (z : ℂ) :
    z - centre t a ∈ closedAxisEllipse 0 (A t) (B t) ↔ z ∈ K t a := by
  simp [K, closedAxisEllipse]

theorem raw_map (t : Time) (a : ℝ) : regEllipseMeasure t a =
    ENNReal.ofReal (scale t) • (raw t).map (centre t a + ·) := by
  have hpre : (centre t a + ·) ⁻¹' K t a = closedAxisEllipse 0 (A t) (B t) := by
    ext z
    simp [K, closedAxisEllipse, add_comm]
  have hK : IsClosed (K t a) := isClosed_le (by fun_prop) continuous_const
  rw [regEllipseMeasure, ← (axes t).2.2.2, raw, ← hpre,
    ← Measure.restrict_map (measurable_const_add _) hK.measurableSet, normalisedArea,
    Measure.map_smul _ (measurable_const_add _).aemeasurable, (measurePreserving_add_left volume _).map_eq]

theorem full_value {μ : Measure ℂ} {z b : ℂ} :
    HasCauchyValue μ z b ↔ μ {z} = 0 ∧ Integrable (fun w : ℂ => (z-w)⁻¹) μ ∧
      b = ∫ w, (z-w)⁻¹ ∂μ := by
  unfold HasCauchyValue IntegrableOn
  apply and_congr_right
  intro h
  have hmem : ∀ᵐ w ∂μ, w ∈ ({z}ᶜ : Set ℂ) := by
    rw [ae_iff]
    simpa using h
  rw [Measure.restrict_eq_self_of_ae_mem hmem]

theorem translate_value {μ : Measure ℂ} {z b : ℂ} (h : HasCauchyValue μ z b)
    (c : ℂ) {k : ℝ} (hk : 0 < k) :
    HasCauchyValue (ENNReal.ofReal k • Measure.map (c+·) μ) (c+z) ((k:ℂ)*b) := by
  obtain ⟨h0,hi,he⟩ := full_value.mp h
  apply full_value.mpr
  have hm : Measurable (fun w : ℂ => (c+z-w)⁻¹) := by fun_prop
  have hfun : (fun w : ℂ => (c+z-w)⁻¹) ∘ (c+·) = fun w : ℂ => (z-w)⁻¹ := by
    funext w
    simp [Function.comp_def]
  constructor
  · rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_const_add _) (measurableSet_singleton _)]
    simpa [show (c+·) ⁻¹' ({c+z} : Set ℂ) = {z} by ext w; simp] using congrArg ((ENNReal.ofReal k)*·) h0
  constructor
  · rw [integrable_smul_measure (ENNReal.ofReal_pos.mpr hk).ne' ENNReal.ofReal_ne_top,
      integrable_map_measure hm.aestronglyMeasurable (measurable_const_add _).aemeasurable, hfun]
    exact hi
  · rw [integral_smul_measure, ENNReal.toReal_ofReal hk.le,
      integral_map (measurable_const_add _).aemeasurable hm.aestronglyMeasurable, he]
    simp [Complex.real_smul]

theorem from_raw (t : Time) (a : ℝ) {z b : ℂ} (h : HasCauchyValue (raw t) (z-centre t a) b) :
    HasCauchyValue (regEllipseMeasure t a) z ((scale t : ℂ)*b) := by
  rw [raw_map]
  simpa using translate_value h (centre t a) (inv_pos.mpr (mul_pos (axes t).1 (axes t).2.1))

theorem inside (ellipse : EllipseCauchyPrinciple) (t : Time) (ht : 0 < (t:ℝ)) (a : ℝ)
    {z : ℂ} (hz : z ∈ K t a) :
    HasCauchyValue (regEllipseMeasure t a) z
      ((scale t : ℂ) * (star (z-centre t a) -
        (((A t-B t)/(A t+B t) : ℝ) : ℂ)*(z-centre t a))) := by
  apply from_raw
  exact (ellipse.values _ _ (axes t).1 (axes t).2.1 (axes_distinct t ht)).1 _ ((shifted t a z).mpr hz)

theorem outside (ellipse : EllipseCauchyPrinciple) (t : Time) (ht : 0 < (t:ℝ)) (a : ℝ)
    {z : ℂ} (hz : z ∉ K t a) : ∃ w : ℂ, 1 < ‖w‖ ∧
      z-centre t a = (mid t : ℂ)*w + (dif t : ℂ)/w ∧
      HasCauchyValue (regEllipseMeasure t a) z ((B t : ℂ)/w) := by
  obtain ⟨w,hw,he,hv⟩ := (ellipse.values _ _ (axes t).1 (axes t).2.1 (axes_distinct t ht)).2
    (z-centre t a) (fun h => hz ((shifted t a z).mp h))
  refine ⟨w,hw,he,?_⟩
  have h := from_raw t a hv
  have hu := (axes t).1
  have hb := (axes t).2.1
  have hs : 0 < A t+B t := add_pos hu hb
  have hc : (A t+B t)*B t = 2 := sum_axes t
  have hr : scale t * ((2*A t*B t)/(A t+B t)) = B t := by
    field_simp [hu.ne',hb.ne',hs.ne']
    linear_combination -hc
  rw [← mul_div_assoc, ← Complex.ofReal_mul, hr] at h
  exact h

theorem regularisedEllipse_cauchy_bound (ellipse : EllipseCauchyPrinciple)
    (t : Ici (0 : ℝ)) (ht : 0 < (t : ℝ)) (a : ℝ) (z : ℂ)
    (hz : z ∉ closedAxisEllipse (regEllipseCentre t a) (regEllipseXRadius t) (regEllipseYRadius t)) :
    ∃ v : ℂ, HasCauchyValue (regEllipseMeasure t a) z v ∧ ‖v‖ ≤ Real.sqrt (1 + (regStrength t : ℝ)) := by
  obtain ⟨w,hw,_,hv⟩ := outside ellipse t ht a hz
  refine ⟨_,hv,?_⟩
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (axes t).2.1]
  change B t / ‖w‖ ≤ B t
  exact (div_le_iff₀ (zero_lt_one.trans hw)).2 (by nlinarith [mul_nonneg (axes t).2.1.le (sub_nonneg.mpr hw.le)])

end ConstrainedGinibre.Stage8.Proofs.Cauchy
end
