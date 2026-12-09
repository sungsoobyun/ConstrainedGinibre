module

public import ConstrainedGinibre.Stage4.Definitions
public import Mathlib.Tactic

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage4.Proofs.Sections

theorem regularised_vertical_section (p : MixedWall) (θ : ℝ) (hθ : θ ∈ Icc 0 Real.pi) :
    {y : ℝ | Complex.mk (boundaryX p θ) y ∈ filledRegion p} =
      Icc (-boundaryY p θ) (boundaryY p θ) := by
  ext y
  change (∃ v ∈ Icc 0 Real.pi, boundaryX p θ = boundaryX p v ∧ |y| ≤ boundaryY p v) ↔ _
  constructor
  · rintro ⟨v, hv, he, hy⟩
    obtain rfl := (boundary_shape p).1.injOn hθ hv he
    exact abs_le.mp hy
  · intro hy
    exact ⟨θ, hθ, rfl, abs_le.mpr hy⟩

theorem regularised_slice_jacobians (p : MixedWall) :
    (∀ θ ∈ Ioo (0 : ℝ) (p.angle : ℝ),
      -deriv (boundaryX p) θ = p.radius * Real.sin θ) ∧
    ∀ θ ∈ Ioo (p.angle : ℝ) Real.pi,
      -deriv (boundaryX p) θ = (1 - (p.strength : ℝ)) * p.radius * Real.sin θ ∧
      (1 / (1 - (p.strength : ℝ))) * (-deriv (boundaryX p) θ) = p.radius * Real.sin θ := by
  have h := boundaryX_hasDerivAt p
  constructor
  · intro θ hθ
    rw [(h.1 θ hθ).deriv]
    ring
  · intro θ hθ
    rw [(h.2 θ hθ).deriv]
    have hpos := sub_pos.mpr (Stage3.Proofs.Basic.strength_lt_one p)
    constructor
    · ring
    · field_simp [ne_of_gt hpos]

theorem regularised_split_measure (p : MixedWall) :
    regularisedMeasure p =
      normalisedArea.restrict (filledRegion p ∩ {z : ℂ | (p.wall : ℝ) < z.re}) +
      ENNReal.ofReal (1 / (1 - (p.strength : ℝ))) •
        normalisedArea.restrict (filledRegion p ∩ {z : ℂ | z.re < (p.wall : ℝ)}) := by
  let A := filledRegion p ∩ {z : ℂ | (p.wall : ℝ) < z.re}
  let B := filledRegion p ∩ {z : ℂ | z.re < (p.wall : ℝ)}
  let c := ENNReal.ofReal (1 / (1 - (p.strength : ℝ)))
  have hs := (boundary_geometry p).2.2.1.measurableSet
  have hA : MeasurableSet A := hs.inter (isOpen_lt continuous_const Complex.continuous_re).measurableSet
  have hB : MeasurableSet B := hs.inter (isOpen_lt Complex.continuous_re continuous_const).measurableSet
  change normalisedArea.withDensity _ = normalisedArea.restrict A + c • normalisedArea.restrict B
  rw [← withDensity_indicator_one hA, ← withDensity_const, ← withDensity_indicator hB,
    ← withDensity_add_left (measurable_one.indicator hA)]
  apply withDensity_congr_ae
  apply ae_of_all
  intro z
  have he := (regularisedMeasure_density_support p).2.2.2.2 z
  change ((regularisedDensity p z : ℝ≥0) : ℝ≥0∞) = _
  rw [← ENNReal.ofReal_coe_nnreal, he]
  by_cases hs' : z ∈ filledRegion p <;> by_cases hr : (p.wall : ℝ) < z.re <;>
    by_cases hl : z.re < (p.wall : ℝ) <;>
    simp [A, B, c, one_div, Set.indicator_apply, hs', hr, hl] <;> linarith

end ConstrainedGinibre.Stage4.Proofs.Sections
end
