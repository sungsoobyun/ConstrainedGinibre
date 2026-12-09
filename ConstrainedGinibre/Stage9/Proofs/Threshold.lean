module

public import ConstrainedGinibre.Stage9.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage8.Proofs.Area

/-! Stage 9. Threshold. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre.Stage9.Proofs.Threshold

open Stage8.Proofs Stage8.Proofs.Geometry

theorem gap (t : Time) (a : ℝ) :
    (a-(C t a+A t))*(1+L t) = (a-B t)*(1-L t) := by
  obtain ⟨_,_,hs,hp⟩ := axes t
  have h1 : 0 < 1+L t := by linarith [(lambda_bounds t).1]
  change (a - (2*L t*a/(1+L t) + A t)) * (1+L t) = _
  field_simp [h1.ne']
  linear_combination A t * hs - B t * hp

theorem regularisedEllipse_threshold_contact (t : Ici (0 : ℝ)) :
    let a := regEllipseYRadius t
    let E := closedAxisEllipse (regEllipseCentre t a) (regEllipseXRadius t) (regEllipseYRadius t)
    let γ (θ : ℝ) := Complex.mk (regEllipseCentre t a + regEllipseXRadius t * Real.cos θ)
      (regEllipseYRadius t * Real.sin θ)
    (∀ θ, γ θ ∈ frontier E) ∧ E ∩ {z : ℂ | z.re = a} = {(a:ℂ)} ∧
      γ 0 = (a:ℂ) ∧ HasDerivAt γ ((regEllipseYRadius t : ℂ)*Complex.I) 0 := by
  dsimp only
  obtain ⟨hu,hv,-,-⟩ := axes t
  have he : C t (B t) + A t = B t := by
    have h := gap t (B t)
    simp only [sub_self,zero_mul] at h
    have h1 : 0 < 1+L t := by linarith [(lambda_bounds t).1]
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · exact (h1.ne' h).elim
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ
    apply (Area.chart_cont (C t (B t)) (A t) (B t)).frontier_preimage_subset (K t (B t))
      (a := Complex.mk (Real.cos θ) (Real.sin θ))
    rw [Area.preimage _ hu hv, frontier_closedBall _ one_ne_zero]
    rw [Metric.mem_sphere,dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm]
    simpa [Complex.normSq_apply, pow_two, add_comm] using Real.sin_sq_add_cos_sq θ
  · ext z
    constructor
    · rintro ⟨hz,hz'⟩
      change z.re = B t at hz'
      change ((z.re - C t (B t))/A t)^2 + (z.im/B t)^2 ≤ 1 at hz
      rw [hz', show B t - C t (B t) = A t by linarith, div_self hu.ne'] at hz
      have hi : z.im / B t = 0 := by nlinarith [sq_nonneg (z.im/B t)]
      apply Set.mem_singleton_iff.mpr
      exact Complex.ext hz' (by simpa using (div_eq_zero_iff.mp hi).resolve_right hv.ne')
    · rintro rfl
      refine ⟨?_, rfl⟩
      change (((B t) - C t (B t))/A t)^2 + (0/B t)^2 ≤ 1
      simp [show B t - C t (B t) = A t by linarith, hu.ne']
  · apply Complex.ext <;> simp [he, C, A, B] at *
  · have hd := ((((Real.hasDerivAt_cos 0).const_mul (A t)).const_add (C t (B t))).ofReal_comp).add
      ((((Real.hasDerivAt_sin 0).const_mul (B t)).ofReal_comp).mul_const Complex.I)
    simp_rw [Complex.mk_eq_add_mul_I]
    simpa only [Pi.add_def, Real.sin_zero, Real.cos_zero,neg_zero,mul_zero,mul_one,Complex.ofReal_zero,
      zero_add] using hd

theorem regularisedEllipse_strict_threshold (t : Ici (0 : ℝ)) (a : ℝ) :
    let E := closedAxisEllipse (regEllipseCentre t a) (regEllipseXRadius t) (regEllipseYRadius t)
    (E ⊆ {z : ℂ | z.re < a} ↔ regEllipseYRadius t < a) ∧
      ((∃ z ∈ E, a < z.re) ↔ a < regEllipseYRadius t) := by
  dsimp only
  obtain ⟨hu,-,-,-⟩ := axes t
  have hx := gap t a
  have h1 : 0 < 1+L t := by linarith [(lambda_bounds t).1]
  have h2 : 0 < 1-L t := sub_pos.mpr (lambda_bounds t).2
  have hlt : C t a + A t < a ↔ B t < a := by
    simpa only [sub_pos,mul_pos_iff_of_pos_right h1,mul_pos_iff_of_pos_right h2] using
      (show 0 < (a-(C t a+A t))*(1+L t) ↔ 0 < (a-B t)*(1-L t) by rw [hx])
  let z := Complex.mk (C t a+A t) 0
  have hz : z ∈ K t a := by simp [z,K,closedAxisEllipse,hu.ne']
  have hb : K t a ⊆ {z : ℂ | z.re ≤ C t a + A t} := (rightmost hu).2 le_rfl
  refine ⟨⟨fun h => hlt.1 (h hz), fun h z' hz' => lt_of_le_of_lt (hb hz') (hlt.2 h)⟩, ?_⟩
  constructor
  · rintro ⟨w,hw,hw'⟩
    by_contra! h
    exact hw'.not_ge ((regularisedEllipse_geometry t a).2.2.2.2.mpr h hw)
  · intro h
    refine ⟨z,hz,?_⟩
    by_contra! hc
    exact h.not_ge ((regularisedEllipse_geometry t a).2.2.2.2.mp ((rightmost hu).2 hc))

end ConstrainedGinibre.Stage9.Proofs.Threshold
end
