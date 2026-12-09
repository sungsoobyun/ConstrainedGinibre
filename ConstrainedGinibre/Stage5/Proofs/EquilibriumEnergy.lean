module

public import ConstrainedGinibre.Stage5.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage5.Proofs.ParamLimit
public import ConstrainedGinibre.Stage5.Proofs.Candidate
public import ConstrainedGinibre.Stage5.Proofs.Modified
public import ConstrainedGinibre.Stage5.Frozen.HardEnergyRobin
public import ConstrainedGinibre.Stage5.Frozen.HardQuadraticMoment
public import ConstrainedGinibre.Stage5.Frozen.HardFirstMoment

open ConstrainedGinibre.Conditional

/-! Stage 5. EquilibriumEnergy. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage5.Proofs.EquilibriumEnergy

theorem equilibriumEnergy_mixed (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple)
    (newton : NewtonianDensityPrinciple) (frostman : QuadraticFrostmanPrinciple)
    (uniq : ClosedGaussianUniquenessPrinciple) (a : ℝ) (ha : a ∈ Ioo (-1 : ℝ) (Real.sqrt 2)) :
    ∃ q : QParam, qWall q = a ∧ IsHardWallEquilibrium a (explicitHardMeasure q) ∧
      ∀ μ : Measure ℂ, IsHardWallEquilibrium a μ →
        (hardWallEnergy a μ : EReal) = (((3 / 4 : ℝ) + mixedRate q : ℝ) : EReal) := by
  obtain ⟨q,hq,hprob,_,_,_,huniq,_⟩ := constrainedEquilibrium_mixed ap kernel weyl removal newton frostman uniq a ha
  obtain ⟨s,hs,hRobin⟩ := Modified.modifiedRobin_mixed ap kernel weyl removal newton a ha
  have heq := qWall_strictMono_bijOn.1.injective (hs.trans hq.symm)
  subst s
  subst a
  letI := hprob
  refine ⟨q,rfl,(huniq _).2 rfl,?_⟩
  intro μ hμ
  rw [(huniq μ).1 hμ,hard_energy_robin ap kernel weyl removal q _ ((hRobin _).2 rfl),
    hard_quadratic_moment ap kernel weyl removal newton frostman]
  have hI := ParamLimit.id_integrable (Candidate.compactSupport q)
  have hre : (∫ z : ℂ, z.re ∂explicitHardMeasure q) = (∫ z : ℂ, z ∂explicitHardMeasure q).re := integral_re hI
  rw [hre,hard_first_moment ap kernel weyl removal]
  simp only [Complex.ofReal_re]
  unfold mixedRate
  congr 1; ring

end ConstrainedGinibre.Stage5.Proofs.EquilibriumEnergy
end
