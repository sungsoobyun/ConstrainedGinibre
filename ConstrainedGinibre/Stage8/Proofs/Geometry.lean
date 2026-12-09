module

public import ConstrainedGinibre.Stage8.Definitions
public import Mathlib.Tactic

/-! Stage 8. Geometry. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre.Stage8.Proofs.Geometry

abbrev Time := Ici (0 : ℝ)
abbrev L (t : Time) : ℝ := regStrength t
abbrev A := regEllipseXRadius
abbrev B := regEllipseYRadius
abbrev C := regEllipseCentre
abbrev K (t : Time) (a : ℝ) := closedAxisEllipse (C t a) (A t) (B t)

theorem lambda_bounds (t : Time) : 0 ≤ L t ∧ L t < 1 := by
  refine ⟨(regStrength t).property.1, ?_⟩
  change (t : ℝ) / (t + 2) < 1
  have ht : 0 ≤ (t:ℝ) := t.property
  exact (div_lt_one (by linarith : 0 < (t : ℝ) + 2)).2 (by linarith)

theorem axes (t : Time) : 0 < A t ∧ 0 < B t ∧ B t ^ 2 = 1 + L t ∧ A t * B t = 1 - L t := by
  obtain ⟨hl, hu⟩ := lambda_bounds t
  have h : 0 < 1 + L t := by linarith
  have hb := Real.sqrt_pos.mpr h
  exact ⟨div_pos (sub_pos.mpr hu) hb, hb, Real.sq_sqrt h.le, div_mul_cancel₀ _ hb.ne'⟩

theorem rightmost {c u v a : ℝ} (hu : 0 < u) :
    closedAxisEllipse c u v ⊆ {z : ℂ | z.re ≤ a} ↔ c + u ≤ a := by
  constructor
  · intro h
    apply h (a := Complex.mk (c + u) 0)
    simp [closedAxisEllipse, hu.ne']
  · intro h z hz
    change ((z.re-c)/u)^2 + (z.im/v)^2 ≤ 1 at hz
    have hx : (z.re-c)/u ≤ 1 := by nlinarith [sq_nonneg (z.im/v), sq_nonneg ((z.re-c)/u-1)]
    have := (div_le_one hu).mp hx
    exact le_trans (by linarith : z.re ≤ c+u) h

theorem disk_set : closedAxisEllipse 0 1 1 = Metric.closedBall (0:ℂ) 1 := by
  ext z
  simp only [closedAxisEllipse, mem_ofPred_eq, sub_zero, div_one, Metric.mem_closedBall, dist_zero_right]
  rw [show z.re^2 + z.im^2 = ‖z‖^2 by rw [Complex.sq_norm, Complex.normSq_apply]; ring]
  constructor
  · intro h
    by_contra! hn
    nlinarith [mul_pos (sub_pos.mpr hn) (show 0 < ‖z‖+1 by positivity)]
  · intro h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1+‖z‖ by positivity)]

theorem centre_identity (t : Time) (a : ℝ) : (1+(t:ℝ))*C t a = (t:ℝ)*a := by
  have ht : 0 ≤ (t:ℝ) := t.property
  have h : L t * ((t:ℝ)+2) = t := div_mul_cancel₀ _ (by linarith)
  have hd : 1 + L t ≠ 0 := by linarith [(lambda_bounds t).1]
  change (1+(t:ℝ))*(2*L t*a/(1+L t)) = _
  rw [← mul_div_assoc, div_eq_iff hd]
  linear_combination a*h

theorem sum_axes (t : Time) : (A t+B t)*B t = 2 := by
  obtain ⟨_,_,h,h'⟩ := axes t
  linarith only [show (A t+B t)*B t = A t*B t+B t^2 by ring,h,h']

theorem axes_distinct (t : Time) (ht : 0 < (t:ℝ)) : A t ≠ B t := by
  have hl : 0 < L t := div_pos ht (by change 0 < (t:ℝ)+2; linarith)
  obtain ⟨_,_,h,h'⟩ := axes t
  intro he
  rw [he, ← sq] at h'
  linarith

theorem regularisedEllipse_geometry (t : Ici (0 : ℝ)) (a : ℝ) :
    let l := (regStrength t : ℝ)
    let A := regEllipseXRadius t
    let B := regEllipseYRadius t
    let c := regEllipseCentre t a
    0 < A ∧ 0 < B ∧ A * B = 1 - l ∧
      closedAxisEllipse c A B =
        {z : ℂ | (1 + l) / (1 - l)^2 * (z.re - c)^2 + z.im^2 / (1 + l) ≤ 1} ∧
      (closedAxisEllipse c A B ⊆ {z : ℂ | z.re ≤ a} ↔ Real.sqrt (1 + l) ≤ a) := by
  dsimp only
  obtain ⟨hA,hB,hs,hp⟩ := axes t
  obtain ⟨hl,hu⟩ := lambda_bounds t
  have h1 : 0 < 1+L t := by linarith
  have h2 : 0 < 1-L t := sub_pos.mpr hu
  refine ⟨hA,hB,hp,?_,?_⟩
  · ext z
    change (((z.re-C t a)/A t)^2 + (z.im/B t)^2 ≤ 1) ↔ _
    change _ ≤ 1 ↔ (1+L t)/(1-L t)^2*(z.re-C t a)^2 + z.im^2/(1+L t) ≤ 1
    apply iff_of_eq
    congr 1
    rw [← hs, ← hp]
    field_simp [hA.ne',hB.ne']
  · rw [rightmost hA]
    change C t a + A t ≤ a ↔ B t ≤ a
    have he : (a - (C t a + A t)) * (1+L t) = (a-B t)*(1-L t) := by
      change (a - (2*L t*a/(1+L t) + A t)) * (1+L t) = _
      field_simp [h1.ne']
      linear_combination A t * hs - B t * hp
    constructor <;> intro h
    · by_contra! hn
      have := mul_nonneg (sub_nonneg.mpr h) h1.le
      rw [he] at this
      exact (mul_neg_of_neg_of_pos (sub_neg.mpr hn) h2).not_ge this
    · by_contra! hn
      have := mul_nonneg (sub_nonneg.mpr h) h2.le
      rw [← he] at this
      exact (mul_neg_of_neg_of_pos (sub_neg.mpr hn) h1).not_ge this

theorem regularisedEllipse_zero (a : ℝ) :
    let t : Ici (0 : ℝ) := ⟨0, Set.mem_Ici.mpr le_rfl⟩
    wallPenalty t a = 0 ∧ regEllipseMeasure t a = circularLaw := by
  dsimp only
  constructor
  · funext z
    simp [wallPenalty]
  · simp [regEllipseMeasure,regEllipseCentre,regEllipseXRadius,regEllipseYRadius,regStrength,
      disk_set,circularLaw]

end ConstrainedGinibre.Stage8.Proofs.Geometry
end
