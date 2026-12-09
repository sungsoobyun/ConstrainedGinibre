module

public import ConstrainedGinibre.Stage3.Definitions
public import ConstrainedGinibre.Stage3.Proofs.Removal
public import ConstrainedGinibre.Stage3.Proofs.MapFar
public import ConstrainedGinibre.Stage3.Proofs.FarField
public import ConstrainedGinibre.Stage3.Proofs.Potential
public import Mathlib.Tactic

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage3.Proofs.Identification

open Removal MapFar FarField Transforms Gluing Potential
open Asymptotics

theorem inv_limit : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
  rw [← Metric.cobounded_eq_cocompact]
  exact tendsto_inv₀_cobounded

theorem far_limits {f : ℂ → ℂ} {c : ℂ}
    (h : (fun z => f z - c/z) =O[cocompact ℂ] (fun z => (z^2)⁻¹)) :
    Tendsto f (cocompact ℂ) (𝓝 0) ∧ Tendsto (fun z => f z*z) (cocompact ℂ) (𝓝 c) := by
  have h0 : Tendsto (fun z : ℂ => (z^2)⁻¹) (cocompact ℂ) (𝓝 0) := by simpa [inv_pow] using inv_limit.pow 2
  have he := h.trans_tendsto h0
  have hc : Tendsto (fun z : ℂ => c/z) (cocompact ℂ) (𝓝 0) := by simpa [div_eq_mul_inv] using inv_limit.const_mul c
  refine ⟨by simpa only [sub_add_cancel, zero_add] using he.add hc, ?_⟩
  have hm := h.mul (isBigO_refl (fun z : ℂ => z) (cocompact ℂ))
  have heq (z : ℂ) : (z^2)⁻¹*z = z⁻¹ := by by_cases hz : z = 0 <;> simp [hz,pow_two]
  have ht := hm.trans_tendsto (show Tendsto (fun z : ℂ => (z^2)⁻¹*z) (cocompact ℂ) (𝓝 0) by simpa [heq] using inv_limit)
  have hn := tendsto_norm_cocompact_atTop (E := ℂ) (Ioi_mem_atTop (0:ℝ))
  apply (show Tendsto (fun z : ℂ => (f z-c/z)*z+c) (cocompact ℂ) (𝓝 c) by simpa using ht.add_const c).congr'
  filter_upwards [hn] with z hz
  have hne : z ≠ 0 := norm_pos_iff.mp hz
  field_simp
  <;> ring

theorem ident (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) (p : MixedWall) :
    regularisedCauchy p = piecewiseCauchy ap p := by
  have hF := far_limits (c := 1) (by simpa using piecewiseCauchy_asymptotic ap p)
  have hC := far_limits (regularisedCauchy_asymptotic p)
  have hd := cauchyDifference_entire ap kernel weyl removal p
  funext z
  have h := hd.apply_eq_of_tendsto_cocompact z (by simpa using hF.1.sub hC.1)
  exact (sub_eq_zero.mp h).symm


theorem regularisedCauchy_identification (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) (p : MixedWall) :
    regularisedCauchy p = piecewiseCauchy ap p ∧
    (∀ z ∈ filledRegion p, regularisedCauchy p z = wallDz p.time p.wall z) ∧
    ∀ w : openExterior, exteriorMap p w + regularisedCauchy p (exteriorMap p w) =
      (p.constantTerm : ℂ) + (p.radius : ℂ) * ((w : ℂ) + (w : ℂ)⁻¹) := by
  have he := ident ap kernel weyl removal p
  refine ⟨he, ?_, ?_⟩
  · rw [he]
    exact (piecewiseCauchy_regular ap p).2.2.1
  · intro w
    rw [he, outside_value]
    unfold exteriorCauchyValue
    ring

theorem regularisedMeasure_mass (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) (p : MixedWall) :
    regularisedMeasure p univ = 1 := by
  have hF := far_limits (c := 1) (by simpa using piecewiseCauchy_asymptotic ap p)
  have hC := far_limits (regularisedCauchy_asymptotic p)
  rw [ident ap kernel weyl removal p] at hC
  have he := tendsto_nhds_unique hC.2 hF.2
  have hm : ((regularisedMeasure p) univ).toReal = 1 := by exact_mod_cast he
  have hμ := (Density.regularisedMeasure_density_support p).2.1
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans (by simp [hm])

theorem regularisedCauchy_distribution (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) (p : MixedWall) :
    let ρ := fun z => ((regularisedDensity p z : ℝ) : ℂ)
    HasWeakDbarOn (piecewiseCauchy ap p) ρ univ ∧ HasWeakDbarOn (regularisedCauchy p) ρ univ := by
  have h := (regularisedCauchy_spec kernel p).2.2
  exact ⟨ident ap kernel weyl removal p ▸ h, h⟩

theorem regularisedEffectivePotential_on_region (ap : AnnularArgumentPrinciple)
    (kernel : CauchyDensityPrinciple) (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple)
    (newton : NewtonianDensityPrinciple) (p : MixedWall) :
    ∀ z ∈ filledRegion p, regularisedEffectivePotential p z = regularisedRobin p := by
  let F := regularisedEffectivePotential p
  have hF := (regularisedEffectivePotential_dz newton p).1
  have hh := (regularisedCauchy_identification ap kernel weyl removal p).2.1
  obtain ⟨x,hx⟩ := (boundary_geometry p).2.2.2.2.1
  have hzero (z : ℂ) (hz : z ∈ filledRegion p) : fderiv ℝ F z = 0 := by
    ext h
    simp [F,effective_derivative newton, hh z hz]
  have he : EqOn F (fun _ => F x) (interior (filledRegion p)) := by
    apply isOpen_interior.eqOn_of_fderiv_eq (boundary_geometry p).2.2.2.2.2.1.isPreconnected
      (hF.differentiable (by norm_num)).differentiableOn (differentiableOn_const (F x)) _ hx rfl
    intro y hy
    simpa using hzero y (interior_subset hy)
  have hc : EqOn F (fun _ => F x) (filledRegion p) := by
    rw [(boundary_geometry p).2.2.2.1]
    exact he.closure hF.continuous continuous_const
  have hb : boundaryPoint p 0 ∈ filledRegion p := by
    apply (Density.compact_region p).isClosed.frontier_subset
    rw [← (boundary_geometry p).2.1]
    exact ⟨1,by simp⟩
  exact fun z hz => (hc hz).trans (hc hb).symm

end ConstrainedGinibre.Stage3.Proofs.Identification
end
