module

public import ConstrainedGinibre.Stage4.Definitions
public import Mathlib.Tactic

open ConstrainedGinibre.Conditional

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage4.Proofs.Families

theorem eventually_mixed (q : QParam) :
    ∀ᶠ t : Ici (0 : ℝ) in atTop, qWall q ∈ mixedWalls (regStrength t) := by
  filter_upwards [regularisedBoundary_tendsto q 1 zero_lt_one] with t ht
  exact ht.choose

theorem fixedWall_regularised_family (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) (q : QParam) :
    ∃ m : Ici (0 : ℝ) → ProbabilityMeasure ℂ, TracksRegularised (qWall q) m := by
  let m (t : Ici (0:ℝ)) : ProbabilityMeasure ℂ :=
    if h : qWall q ∈ mixedWalls (regStrength t) then
      let p : MixedWall := ⟨t,⟨qWall q,h⟩⟩
      ⟨regularisedMeasure p,⟨regularisedMeasure_mass ap kernel weyl removal p⟩⟩
    else ⟨Measure.dirac 0,inferInstance⟩
  refine ⟨m,?_⟩
  filter_upwards [eventually_mixed q] with t ht
  exact ⟨ht,by simp [m,ht]⟩

theorem fixedWall_equilibria_iff (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple)
    (newton : NewtonianDensityPrinciple) (frostman : QuadraticFrostmanPrinciple)
    (q : QParam) (m : Ici (0 : ℝ) → ProbabilityMeasure ℂ) :
    (∀ᶠ t in atTop, IsQuadraticEquilibrium (wallPenalty t (qWall q)) (m t : Measure ℂ)) ↔
      TracksRegularised (qWall q) m := by
  constructor
  · intro he
    filter_upwards [eventually_mixed q,he] with t ht h
    exact ⟨ht,((regularisedEquilibrium_mixed ap kernel weyl removal newton frostman
      ⟨t,⟨qWall q,ht⟩⟩).2.2 _).mp h⟩
  · intro he
    filter_upwards [he] with t ht
    obtain ⟨h,hm⟩ := ht
    exact ((regularisedEquilibrium_mixed ap kernel weyl removal newton frostman
      ⟨t,⟨qWall q,h⟩⟩).2.2 _).mpr hm

end ConstrainedGinibre.Stage4.Proofs.Families
end
