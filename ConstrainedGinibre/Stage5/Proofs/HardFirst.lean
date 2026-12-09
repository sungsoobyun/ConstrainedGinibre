module

public import ConstrainedGinibre.Stage5.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage5.Proofs.ParamLimit
public import ConstrainedGinibre.Stage5.Proofs.Candidate
public import ConstrainedGinibre.Stage5.Frozen.RegularisedFirstMoment
public import ConstrainedGinibre.Stage5.Frozen.HardParameterIdentities

open ConstrainedGinibre.Conditional

/-! Stage 5. HardFirst. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage5.Proofs.HardFirst

theorem hard_first_moment (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) (q : QParam) :
    (∫ z : ℂ, z ∂explicitHardMeasure q) =
      (((2 / 3 : ℝ) * ((3 - qRadius q ^ 2) * qWall q - 2 * qRadius q * (q : ℝ)) : ℝ) : ℂ) := by
  letI := Path.fixedWallFilter_neBot q
  letI (p : MixedWall) : IsFiniteMeasure (regularisedMeasure p) := (regularisedMeasure_density_support p).2.1
  letI := Candidate.finite q
  let μ := explicitHardMeasure q
  let m := (2/3:ℝ)*((3-qRadius q^2)*qWall q-2*qRadius q*(q:ℝ))
  let m' := fun p : MixedWall => p.constantTerm-2*p.strength*p.radius^3*Real.sin p.angle^3/(3*Real.pi)
  have hlimit : Tendsto m' (fixedWallFilter q) (𝓝 m) := by
    have h := (ParamLimit.constantTerm q).sub (((((tendsto_const_nhds (x := (2:ℝ))).mul
      (ParamLimit.strength q)).mul ((Geometry.radius_tendsto q).pow 3)).mul (((Real.continuous_sin.tendsto _).comp (ParamLimit.angle q)).pow 3)).div_const (3*Real.pi))
    convert h using 2 <;> try rfl
    dsimp [m]
    linear_combination (norm := ring_nf) -(2*qRadius q/3)*(hard_parameter_identities q).1
  obtain ⟨K,hK,hν,hm⟩ := TestIntegrals.common_compact q
  have hcoord (j : ℂ → ℝ) (hj : Continuous j) : Tendsto (fun p => ∫ z, j z ∂regularisedMeasure p)
      (fixedWallFilter q) (𝓝 (∫ z, j z ∂μ)) :=
    TestIntegrals.moving_integral hK hν hm (TestIntegrals.test_tendsto q) (x := fun _ => (0:ℂ))
      (k := fun z => j z.2) tendsto_const_nhds (hj.comp continuous_snd)
  have hi (p : MixedWall) := ParamLimit.id_integrable (μ := regularisedMeasure p)
    ((regularisedMeasure_density_support p).2.2.1.symm ▸ (boundary_geometry p).2.2.1)
  have hl := ParamLimit.id_integrable (Candidate.compactSupport q)
  have hRe (p : MixedWall) : (∫ z : ℂ, z.re ∂regularisedMeasure p) = m' p := by
    calc _ = (∫ z : ℂ, z ∂regularisedMeasure p).re := integral_re (hi p)
         _ = _ := by rw [regularised_first_moment ap kernel weyl removal]; rfl
  have hIm (p : MixedWall) : (∫ z : ℂ, z.im ∂regularisedMeasure p) = 0 := by
    calc _ = (∫ z : ℂ, z ∂regularisedMeasure p).im := integral_im (hi p)
         _ = _ := by rw [regularised_first_moment ap kernel weyl removal]; rfl
  apply Complex.ext
  · change (∫ z : ℂ, z ∂μ).re = m
    rw [← show (∫ z : ℂ, z.re ∂μ) = (∫ z : ℂ, z ∂μ).re from integral_re hl]
    exact tendsto_nhds_unique (hcoord _ Complex.continuous_re) (hlimit.congr fun p => (hRe p).symm)
  · change (∫ z : ℂ, z ∂μ).im = 0
    rw [← show (∫ z : ℂ, z.im ∂μ) = (∫ z : ℂ, z ∂μ).im from integral_im hl]
    exact tendsto_nhds_unique (hcoord _ Complex.continuous_im) (tendsto_const_nhds.congr fun p => (hIm p).symm)

end ConstrainedGinibre.Stage5.Proofs.HardFirst
end
