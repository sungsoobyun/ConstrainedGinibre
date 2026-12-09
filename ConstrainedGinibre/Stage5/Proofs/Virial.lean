module

public import ConstrainedGinibre.Stage5.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage5.Proofs.Candidate
public import ConstrainedGinibre.Stage5.Proofs.Dilation

open ConstrainedGinibre.Conditional

/-! Stage 5. Virial. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage5.Proofs.Virial

theorem hard_quadratic_moment (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple)
    (newton : NewtonianDensityPrinciple) (frostman : QuadraticFrostmanPrinciple) (q : QParam) :
    (∫ z : ℂ, ‖z‖ ^ 2 ∂explicitHardMeasure q) =
      1 / 2 + qWall q * ∫ z : ℂ, z.re ∂explicitHardMeasure q := by
  let μ := explicitHardMeasure q
  let a := qWall q
  haveI : IsProbabilityMeasure μ := by dsimp [μ]; rw [← sliceLimit_decomposition]; exact sliceLimit_mass ap kernel weyl removal q
  let m := ∫ z : ℂ, z.re ∂μ
  let M := ∫ z : ℂ, ‖z‖^2 ∂μ
  let g := fun v : ℝ => -Real.log v + (((v^2-1)*M + (2*a*v*(1-v))*m) + a^2*(1-v)^2)
  have hM : Integrable (fun z : ℂ => ‖z‖^2) μ := Candidate.moment_integrable q
  have hm : Integrable (fun z : ℂ => z.re) μ := Stage4.Proofs.SignedEnergy.integrable_compact
    Complex.continuous_re (Candidate.compactSupport q) Measure.support_mem_ae
  have hloc : IsLocalMin g 1 := by
    filter_upwards [lt_mem_nhds (by norm_num : (0:ℝ) < 1)] with v hv
    let T := hardDilation a v
    have hT : Continuous T := by change Continuous (fun z : ℂ => (a:ℂ)+(v:ℂ)*(z-(a:ℂ))); fun_prop
    let η : ProbabilityMeasure ℂ := ProbabilityMeasure.map (⟨μ,inferInstance⟩ : ProbabilityMeasure ℂ) T
    have hmin := (sliceLimit_minimises ap kernel weyl removal newton frostman q).2 η
    rw [sliceLimit_decomposition] at hmin
    have hi := Dilation.hard_dilation_energy ap kernel weyl removal q v hv
    have hfin := sliceLimit_energy_lt_top q
    rw [sliceLimit_decomposition] at hfin
    have he := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hmin
    change (hardWallEnergy a μ : EReal) ≤ (hardWallEnergy a (Measure.map T μ) : EReal) at he
    rw [hi,← EReal.coe_ennreal_toReal hfin.ne,← EReal.coe_add,EReal.coe_le_coe_iff] at he
    have hpoly (z : ℂ) : ‖T z‖^2-‖z‖^2 = ((v^2-1)*‖z‖^2+(2*a*v*(1-v))*z.re)+a^2*(1-v)^2 := by
      simp [T,hardDilation,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
      ring
    change _ ≤ _ + (-Real.log v + ∫ z, (‖T z‖^2-‖z‖^2) ∂μ) at he
    simp_rw [hpoly] at he
    have hsum : Integrable (fun z : ℂ => (v^2-1)*‖z‖^2+(2*a*v*(1-v))*z.re) μ := (hM.const_mul _).add (hm.const_mul _)
    rw [integral_add hsum (integrable_const _),
      integral_add (hM.const_mul _) (hm.const_mul _),integral_const_mul,integral_const_mul] at he
    change g 1 ≤ g v
    simp only [g,Real.log_one,neg_zero,one_pow,sub_self,zero_mul,mul_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_add,add_zero]
    simp [m,M] at he ⊢
    linarith
  have hd : HasDerivAt g (-1+2*M-2*a*m) 1 := by
    have H := hasDerivAt_id (1:ℝ)
    have h1 := (hasDerivAt_const (1:ℝ) (1:ℝ)).sub H
    have h2 := ((H.pow 2).sub_const 1).mul_const M
    have h3 := (((H.const_mul (2*a)).mul h1).mul_const m)
    have h4 := (h1.pow 2).const_mul (a^2)
    convert ((Real.hasDerivAt_log (by norm_num : (1:ℝ) ≠ 0)).neg.add ((h2.add h3).add h4)) using 1
    · funext v; rfl
    · simp; ring
  have h := hloc.hasDerivAt_eq_zero hd
  change M = 1/2+a*m
  linarith

end ConstrainedGinibre.Stage5.Proofs.Virial
end
