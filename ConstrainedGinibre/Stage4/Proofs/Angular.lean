module

public import ConstrainedGinibre.Stage4.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage4.Proofs.Fubini
public import ConstrainedGinibre.Stage4.Frozen.RegularisedVerticalSection
public import ConstrainedGinibre.Stage4.Frozen.RegularisedSplitMeasure

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage4.Proofs.Angular

theorem horizontal_bounds (p : MixedWall) {z : ℂ} (hz : z ∈ filledRegion p) :
    boundaryX p Real.pi ≤ z.re ∧ z.re ≤ boundaryX p 0 := by
  obtain ⟨v,hv,he,_⟩ := hz
  rw [he]
  have hm := (boundary_shape p).1.antitoneOn
  exact ⟨hm hv ⟨Real.pi_pos.le,le_rfl⟩ hv.2,hm ⟨le_rfl,Real.pi_pos.le⟩ hv hv.1⟩

theorem no_vertical_mass (x : ℝ) : ∀ᵐ z ∂normalisedArea, z.re ≠ x := by
  rw [ae_iff]; simpa using Stage3.Proofs.Density.wall_null x

theorem side_chart (p : MixedWall) (φ : BoundedContinuousFunction ℂ ℝ) {l r k : ℝ}
    (hl : 0 ≤ l) (hr : r ≤ Real.pi) (hlr : l ≤ r) (hk : 0 ≤ k)
    (hd : ∀ θ ∈ Ioo l r, HasDerivAt (boundaryX p) (-k * Real.sin θ) θ) :
    (∫ z in filledRegion p ∩ Complex.re ⁻¹' Ioo (boundaryX p r) (boundaryX p l), φ z ∂normalisedArea) =
      k / Real.pi * ∫ θ in Ioo l r, angularSlice p φ θ := by
  have sub : Icc l r ⊆ Icc 0 Real.pi := Icc_subset_Icc hl hr
  have hm := (boundary_shape p).1.mono sub
  have hrange := (boundary_regularity p).1.continuousOn.image_Ioo_of_strictAntiOn hlr hm
  have hS := (boundary_geometry p).2.2.1
  rw [Fubini.area_fubini_slice _ hS.measurableSet hS.measure_lt_top.ne _ measurableSet_Ioo,
    ← hrange, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun v hv => (hd v hv).hasDerivWithinAt) (hm.injOn.mono Ioo_subset_Icc_self)]
  have hi : (∫ v in Ioo l r, |-(k) * Real.sin v| • Fubini.sectionIntegral (filledRegion p) φ (boundaryX p v)) =
      k * ∫ v in Ioo l r, angularSlice p φ v := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro v hv
    have hθ := sub (Ioo_subset_Icc_self hv)
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    have he : (Complex.mk (boundaryX p v)) ⁻¹' filledRegion p =
        Icc (-boundaryY p v) (boundaryY p v) := regularised_vertical_section p v hθ
    have hsec : Fubini.sectionIntegral (filledRegion p) φ (boundaryX p v) = verticalIntegral φ (boundaryX p v) (boundaryY p v) := by
      unfold Fubini.sectionIntegral verticalIntegral
      rw [he,integral_Icc_eq_integral_Ioo]
    change |-(k)*Real.sin v| • Fubini.sectionIntegral (filledRegion p) φ (boundaryX p v) = k * angularSlice p φ v
    rw [hsec,abs_of_nonpos (by nlinarith [mul_nonneg hk hs])]
    simp only [smul_eq_mul,angularSlice,verticalIntegral]
    ring
  rw [hi]
  ring

theorem regularised_half_slice_integrals (p : MixedWall) (φ : BoundedContinuousFunction ℂ ℝ) :
    (∫ z in filledRegion p ∩ {z : ℂ | (p.wall : ℝ) < z.re}, φ z ∂normalisedArea) =
      p.radius / Real.pi * (∫ θ in Ioo 0 (p.angle : ℝ), angularSlice p φ θ) ∧
    (1 / (1 - (p.strength : ℝ))) *
        (∫ z in filledRegion p ∩ {z : ℂ | z.re < (p.wall : ℝ)}, φ z ∂normalisedArea) =
      p.radius / Real.pi * ∫ θ in Ioo (p.angle : ℝ) Real.pi, angularSlice p φ θ := by
  have ep := boundary_endpoints_contact p
  have ha := p.angle.property
  have hgap := sub_pos.mpr (Stage3.Proofs.Basic.strength_lt_one p)
  have hR := Stage3.Proofs.Basic.radius_pos p
  have hright : (filledRegion p ∩ {z : ℂ | (p.wall:ℝ) < z.re}) =ᵐ[normalisedArea]
      filledRegion p ∩ Complex.re ⁻¹' Ioo (boundaryX p p.angle) (boundaryX p 0) := by
    filter_upwards [no_vertical_mass (boundaryX p 0)] with z hz
    rw [ep.2.2.2.2.1]
    change (_ ∧ _) ↔ _ ∧ _ ∧ _
    exact ⟨fun h => ⟨h.1,h.2,lt_of_le_of_ne (horizontal_bounds p h.1).2 hz⟩,fun h => ⟨h.1,h.2.1⟩⟩
  have hleft : (filledRegion p ∩ {z : ℂ | z.re < (p.wall:ℝ)}) =ᵐ[normalisedArea]
      filledRegion p ∩ Complex.re ⁻¹' Ioo (boundaryX p Real.pi) (boundaryX p p.angle) := by
    filter_upwards [no_vertical_mass (boundaryX p Real.pi)] with z hz
    rw [ep.2.2.2.2.1]
    change (_ ∧ _) ↔ _ ∧ _ ∧ _
    exact ⟨fun h => ⟨h.1,lt_of_le_of_ne (horizontal_bounds p h.1).1 hz.symm,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  rw [setIntegral_congr_set hright,setIntegral_congr_set hleft]
  refine ⟨side_chart p φ le_rfl ha.2.le ha.1.le hR.le (boundaryX_hasDerivAt p).1,?_⟩
  rw [side_chart p φ ha.1.le le_rfl ha.2.le (mul_nonneg hgap.le hR.le)
    (fun v hv => by simpa only [neg_mul] using (boundaryX_hasDerivAt p).2 v hv)]
  field_simp [hgap.ne']

theorem regularised_slice_formula (p : MixedWall) (φ : BoundedContinuousFunction ℂ ℝ) :
    (∫ z, φ z ∂regularisedMeasure p) =
      p.radius / Real.pi * ∫ θ in Ioo 0 Real.pi, angularSlice p φ θ := by
  let A := filledRegion p ∩ {z : ℂ | (p.wall:ℝ) < z.re}
  let B := filledRegion p ∩ {z : ℂ | z.re < (p.wall:ℝ)}
  have hf := Stage3.Proofs.Density.area_lt_top p
  have hfin (s : Set ℂ) (hs : s ⊆ filledRegion p) : IsFiniteMeasure (normalisedArea.restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hs).trans_lt hf⟩
  letI : IsFiniteMeasure (normalisedArea.restrict A) := hfin A inter_subset_left
  letI : IsFiniteMeasure (normalisedArea.restrict B) := hfin B inter_subset_left
  let c := ENNReal.ofReal (1 / (1 - (p.strength : ℝ)))
  have hgap := sub_pos.mpr (Stage3.Proofs.Basic.strength_lt_one p)
  letI : IsFiniteMeasure (c • normalisedArea.restrict B) := ⟨by
    rw [smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  rw [regularised_split_measure]
  change (∫ z, φ z ∂(normalisedArea.restrict A + c • normalisedArea.restrict B)) = _
  rw [integral_add_measure (φ.integrable _) (φ.integrable _),integral_smul_measure]
  change (∫ z in A, φ z ∂normalisedArea) + ENNReal.toReal c * (∫ z in B, φ z ∂normalisedArea) = _
  rw [show c.toReal = 1 / (1 - (p.strength:ℝ)) from ENNReal.toReal_ofReal (by positivity)]
  obtain ⟨hA,hB⟩ := regularised_half_slice_integrals p φ
  rw [show (∫ z in A, φ z ∂normalisedArea) = _ from hA,
    show _ * (∫ z in B, φ z ∂normalisedArea) = _ from hB, ← mul_add]
  congr 1
  have fcont : Continuous (angularSlice p φ) :=
    ((Fubini.vertical_cont φ).comp ((boundary_regularity p).1.prodMk (boundary_regularity p).2.1)).mul Real.continuous_sin
  have H := intervalIntegral.integral_add_adjacent_intervals
    (fcont.intervalIntegrable (μ := volume) 0 (p.angle:ℝ)) (fcont.intervalIntegrable (p.angle:ℝ) Real.pi)
  simpa only [intervalIntegral.integral_of_le p.angle.property.1.le,intervalIntegral.integral_of_le p.angle.property.2.le,
    intervalIntegral.integral_of_le Real.pi_pos.le,integral_Ioc_eq_integral_Ioo] using H

end ConstrainedGinibre.Stage4.Proofs.Angular
end
