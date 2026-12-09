module

public import ConstrainedGinibre.Stage3.Definitions
public import ConstrainedGinibre.Stage3.Proofs.Axis
public import ConstrainedGinibre.Stage3.Proofs.FiniteEnergy
public import Mathlib.Tactic

open ConstrainedGinibre.Conditional

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage3.Proofs.Equilibrium

open Axis Directions Orientation Identification Potential Density FiniteEnergy Transforms

theorem regularisedEulerLagrange (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) (newton : NewtonianDensityPrinciple)
    (p : MixedWall) :
    (∀ z ∈ (regularisedMeasure p).support, regularisedEffectivePotential p z = regularisedRobin p) ∧
    ∀ z : ℂ, regularisedRobin p ≤ regularisedEffectivePotential p z := by
  let F := regularisedEffectivePotential p
  have hinside := regularisedEffectivePotential_on_region ap kernel weyl removal newton p
  have hc := (regularisedCauchy_identification ap kernel weyl removal p).2.1
  have haxis := (regularisedEffectivePotential_real_axis ap kernel weyl removal newton p).2.2.2
  have hF := (regularisedEffectivePotential_dz newton p).1.differentiable (by norm_num)
  refine ⟨fun z hz => hinside z ((regularisedMeasure_density_support p).2.2.1 ▸ hz), ?_⟩
  intro z
  let ray (y : ℝ) := (z.re:ℂ)+(y:ℂ)*Complex.I
  let d (y : ℝ) := fderiv ℝ F (ray y) Complex.I
  have hd (y : ℝ) : HasDerivAt (fun t => F (ray t)) (d y) y := by
    have hr : HasDerivAt ray Complex.I y := by
      simpa [ray] using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (z.re:ℂ)
    exact (hF (ray y)).hasFDerivAt.comp_hasDerivAt y hr
  have sign (y : ℝ) : (y < 0 → d y ≤ 0) ∧ (0 < y → 0 ≤ d y) := by
    by_cases hi : ray y ∈ filledRegion p
    · have he : d y = 0 := by simp [d,F,effective_derivative newton,hc _ hi]
      simp [he]
    obtain ⟨w,hw,_⟩ := (exteriorMap_preimages ap p (ray y)).1 hi
    have hY : (exteriorMap p w).im = y := by rw [hw]; simp [ray,Complex.mul_im]
    obtain ⟨he,hpos⟩ := regularisedEffectivePotential_vertical ap kernel weyl removal newton p w
    have he' : d y = 2*p.radius*(w:ℂ).im*(1-(‖(w:ℂ)‖^2)⁻¹) := by simpa only [hw,d,F] using he
    constructor
    · intro hy
      have hw' : (w:ℂ).im ≤ 0 := by
        by_contra! hh
        have h := (exteriorMap_halfPlane ap p w).2.mpr hh
        linarith
      have hn : 1 < ‖(w:ℂ)‖ := w.property
      have hs : 1 < ‖(w:ℂ)‖^2 := by nlinarith [sq_nonneg (‖(w:ℂ)‖-1)]
      rw [he']
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by norm_num) (Basic.radius_pos p).le) hw') (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hs).le)
    · intro hy
      simpa only [hw,d,F] using (hpos (hY.trans_gt hy)).le
  have hmin := line_minimum (f := fun y => F (ray y)) (d := d) (a := 0) (b := 0) (c := F (ray 0))
    le_rfl hd (fun y hy => (sign y).1 hy) (fun y hy => (sign y).2 hy) (fun y hy => by
      rw [show y = 0 from le_antisymm hy.2 hy.1])
  have h0 : ray 0 = (z.re:ℂ) := by simp [ray]
  have hz : ray z.im = z := Complex.re_add_im z
  exact (haxis z.re).trans (by simpa only [h0,hz] using hmin z.im)

theorem regularisedEquilibrium_mixed (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) (newton : NewtonianDensityPrinciple)
    (frostman : QuadraticFrostmanPrinciple) (p : MixedWall) :
    IsProbabilityMeasure (regularisedMeasure p) ∧ (regularisedMeasure p).support = filledRegion p ∧
    ∀ μ : Measure ℂ, IsQuadraticEquilibrium (wallPenalty p.time p.wall) μ ↔ μ = regularisedMeasure p := by
  let μ := regularisedMeasure p
  let V := wallPenalty p.time p.wall
  have hm : IsProbabilityMeasure μ := ⟨regularisedMeasure_mass ap kernel weyl removal p⟩
  have hs := (regularisedMeasure_density_support p).2.2.1
  obtain ⟨he,hl⟩ := regularisedEulerLagrange ap kernel weyl removal newton p
  have hu := regularisedLogPotential_spec newton p
  have hStrict := frostman.sufficesForMinimum V μ (regularisedLogPotential p) (regularisedRobin p)
    (Field.regularisedQ_regular p.time p.wall).1 (Basic.quadraticField_growth V) hm
    (by change IsCompact (regularisedMeasure p).support; rw [hs]; exact compact_region p)
    (regularisedEnergy_finite p) hu.1.continuous (fun z => (hu.2 z).2.2.1) he hl
  refine ⟨hm,hs,fun ν => ⟨?_,?_⟩⟩
  · rintro ⟨hν,hminimal⟩
    by_contra hn
    let ν' : ProbabilityMeasure ℂ := ⟨ν,hν⟩
    let μ' : ProbabilityMeasure ℂ := ⟨μ,hm⟩
    exact (hStrict ν' hn).not_ge (hminimal μ')
  · rintro rfl
    refine ⟨hm,fun η => ?_⟩
    by_cases h : (η:Measure ℂ) = μ
    · rw [h]
    · exact (hStrict η h).le

end ConstrainedGinibre.Stage3.Proofs.Equilibrium
end
