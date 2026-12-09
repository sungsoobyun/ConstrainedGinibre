module

public import ConstrainedGinibre.Stage5.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage5.Proofs.Disk
public import ConstrainedGinibre.Stage3.Proofs.Density

open ConstrainedGinibre.Conditional

/-! Stage 5. FirstMoment. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage5.Proofs.FirstMoment

open Metric

theorem regularised_first_moment (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) (p : MixedWall) :
    (∫ z : ℂ, z ∂regularisedMeasure p) =
      ((p.constantTerm - 2 * p.strength * p.radius ^ 3 * Real.sin p.angle ^ 3 /
        (3 * Real.pi) : ℝ) : ℂ) := by
  let μ := regularisedMeasure p
  haveI : IsProbabilityMeasure μ := ⟨regularisedMeasure_mass ap kernel weyl removal p⟩
  let G := Disk.scaled p
  let L := Disk.linearTerm p
  let R : ℂ := p.radius
  let c : ℂ := p.constantTerm
  have hR : R ≠ 0 := by dsimp [R]; exact_mod_cast (Stage3.Proofs.Basic.radius_pos p).ne'
  let g := fun u z : ℂ => z*G u/(G u-u*z)
  have hc : ContinuousAt G 0 := (Disk.scaled_cont p).continuousAt (closedBall_mem_nhds _ zero_lt_one)
  have hg0 (z : ℂ) : g 0 z = z := by simp [g,G,div_eq_mul_inv,mul_assoc,hR,R] <;> field_simp [hR]
  have hg (w : ℂ) : ContinuousAt g.uncurry (0,w) := by
    have hGfst : ContinuousAt (fun t : ℂ × ℂ => G t.1) (0,w) := ContinuousAt.comp (g := G) (f := Prod.fst) hc continuous_fst.continuousAt
    apply ContinuousAt.div
    · exact continuous_snd.continuousAt.mul hGfst
    · exact hGfst.sub (continuous_fst.mul continuous_snd).continuousAt
    · simpa [G] using (Stage3.Proofs.Basic.radius_pos p).ne'
  have hK := Stage3.Proofs.Density.compact_region p
  obtain ⟨M,hM,hb⟩ := hK.isBounded.exists_pos_norm_le
  have hmem : filledRegion p ∈ ae μ := (regularisedMeasure_density_support p).2.2.1 ▸ Measure.support_mem_ae
  have hi : Tendsto (fun u => ∫ z, g u z ∂μ) (𝓝 (0:ℂ)) (𝓝 (∫ z : ℂ, z ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => M+1)
    · exact .of_forall fun u => (show Measurable (g u) by dsimp [g]; fun_prop).aestronglyMeasurable
    · have hU : ∀ᶠ u in 𝓝 (0:ℂ), ∀ z ∈ filledRegion p, ‖g u z‖ < M+1 := by
        apply hK.eventually_forall_of_forall_eventually
        intro w hw
        apply (hg w).norm.eventually_lt_const
        change ‖g 0 w‖ < M+1
        rw [hg0]; linarith [hb w hw]
      exact hU.mono fun u hu => Filter.mem_of_superset hmem fun z hz => (hu z hz).le
    · exact integrable_const _
    · apply Eventually.of_forall
      intro z
      have hpoint : Tendsto (fun u => g u z) (𝓝 (0:ℂ)) (𝓝 (g 0 z)) := (hg z).tendsto.comp (tendsto_id.prodMk_nhds (tendsto_const_nhds (x := z)))
      simpa only [hg0] using hpoint
  let f := fun u => G u*((c+u*L u)*(R-L u)-R*Disk.tail p u)
  have he : (fun u => ∫ z, g u z ∂μ) =ᶠ[𝓝[≠] (0:ℂ)] f := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) zero_lt_one)] with u hu hball
    have hu' : u ≠ 0 := hu
    obtain ⟨w,hw,hG⟩ := Disk.scaled_open p hu' (mem_ball_zero_iff.mp hball)
    let E := exteriorMap p w
    have hG' : G u = u*E := hG
    have hC := (regularisedCauchy_identification ap kernel weyl removal p).2.2 w
    change E+regularisedCauchy p E = c+R*((w:ℂ)+(w:ℂ)⁻¹) at hC
    rw [hw,inv_inv] at hC
    have hV := (regularisedCauchy_spec kernel p).1 E
    have hμ : ∀ᵐ z ∂regularisedMeasure p, z ∈ ({E}ᶜ : Set ℂ) := by
      rw [ae_iff]; simpa using hV.1
    have hI := hV.2.1
    rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hμ] at hI
    have hval : (∫ z, (E-z)⁻¹ ∂μ) = regularisedCauchy p E := by
      unfold regularisedCauchy
      rw [Measure.restrict_eq_self_of_ae_mem hμ]
    have hInt : (∫ z, g u z ∂μ) = E*(E*regularisedCauchy p E-1) := by
      have hpt : g u =ᵐ[μ] fun z => E*(E*(E-z)⁻¹-1) := by
        filter_upwards [hμ] with z hz
        have hz' : E-z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
        dsimp [g]; rw [hG']; have hd : u*E-u*z ≠ 0 := by rw [← mul_sub]; exact mul_ne_zero hu' hz'
        field_simp [hd,hz']; ring
      rw [integral_congr_ae hpt,integral_const_mul,integral_sub (hI.const_mul _) (integrable_const _),
        integral_const_mul,hval]; simp
    rw [hInt]
    have hpoly : R+c*u+u^2*L u = G u := rfl
    have hE : E = R/u+c+u*L u := by
      apply (mul_right_cancel₀ (b := u) hu')
      rw [← mul_comm u E,← hG',← hpoly]; field_simp [hu'] <;> ring
    have hCC : regularisedCauchy p E = u*(R-L u) := by linear_combination (norm := ring_nf) hC - hE
    change _ = G u*((c+u*L u)*(R-L u)-R*Disk.tail p u)
    rw [hCC,hE,← hpoly]
    dsimp only [L,Disk.linearTerm,R,c]
    push_cast
    field_simp [hu',show (p.radius:ℂ) ≠ 0 from hR]; ring
  have ht : ContinuousAt (Disk.tail p) 0 := (Disk.tail_cont p).continuousAt (closedBall_mem_nhds _ zero_lt_one)
  have hL : ContinuousAt L 0 := (Disk.linear_cont p).continuousAt (closedBall_mem_nhds _ zero_lt_one)
  have hf : ContinuousAt f 0 := by dsimp only [f]; fun_prop (disch := assumption)
  have hh := tendsto_nhds_unique ((hi.mono_left nhdsWithin_le_nhds).congr' he) hf.continuousWithinAt.tendsto
  rw [hh]
  simp [f,G,L,c,R,Disk.tail_zero]
  push_cast
  field_simp [show (p.radius:ℂ) ≠ 0 from hR] <;> ring

end ConstrainedGinibre.Stage5.Proofs.FirstMoment
end
