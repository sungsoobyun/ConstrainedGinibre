module

public import ConstrainedGinibre.Stage3.Definitions
public import ConstrainedGinibre.Stage3.Proofs.Field
public import ConstrainedGinibre.Stage3.Proofs.Transforms
public import Mathlib.Tactic

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage3.Proofs.Potential

open Field Transforms

theorem effective_derivative (newton : NewtonianDensityPrinciple) (p : MixedWall) (z h : ℂ) :
    fderiv ℝ (regularisedEffectivePotential p) z h =
      2 * ((wallDz p.time p.wall z - regularisedCauchy p z)*h).re := by
  have hn := regularisedLogPotential_spec newton p
  have hq := regularisedQ_regular p.time p.wall
  have hu := (hn.1.differentiable (by norm_num) z).hasFDerivAt.const_mul 2
  have hd := hu.add ((hq.2.1.differentiable (by norm_num) z).hasFDerivAt)
  change HasFDerivAt (regularisedEffectivePotential p) _ z at hd
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    (hn.2 z).2.2.2.2, hq.2.2.2, sub_mul, Complex.sub_re]
  ring

theorem regularisedEffectivePotential_dz (newton : NewtonianDensityPrinciple) (p : MixedWall) :
    ContDiff ℝ 1 (regularisedEffectivePotential p) ∧
    ∀ z : ℂ, wirtingerReal (regularisedEffectivePotential p) z = wallDz p.time p.wall z - regularisedCauchy p z := by
  have hu := (regularisedLogPotential_spec newton p).1
  have hq := (regularisedQ_regular p.time p.wall).2.1
  refine ⟨(contDiff_const.mul hu).add hq, fun z => ?_⟩
  unfold wirtingerReal
  rw [effective_derivative newton, effective_derivative newton]
  generalize wallDz p.time p.wall z - regularisedCauchy p z = c
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im] <;> ring

end ConstrainedGinibre.Stage3.Proofs.Potential
end
