module

public import ConstrainedGinibre.Stage6.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage5.Proofs.Candidate

open ConstrainedGinibre.Conditional

/-! Stage 6. Minimum. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre.Stage6.Proofs.Minimum

theorem hardMinimum_mixed (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) (newton : NewtonianDensityPrinciple)
    (frostman : QuadraticFrostmanPrinciple) (uniq : ClosedGaussianUniquenessPrinciple) (q : QParam) :
    quadraticWeightedEnergy 0 (explicitHardMeasure q) = gaussianMinimum (hardHalfPlane (qWall q)) ∧
    (gaussianMinimum (hardHalfPlane (qWall q)) : EReal) = (((3/4 : ℝ) + mixedRate q : ℝ) : EReal) := by
  let a := qWall q
  have ha : a ∈ Ioo (-1 : ℝ) (Real.sqrt 2) := qWall_strictMono_bijOn.2.mapsTo (mem_univ q)
  obtain ⟨p, hp, hm, he⟩ := equilibriumEnergy_mixed ap kernel weyl removal newton frostman uniq a ha
  have hpq : p = q := qWall_strictMono_bijOn.1.injective hp
  subst p
  let ν : ProbabilityMeasure ℂ := ⟨explicitHardMeasure q, hm.1⟩
  have hs := Stage5.Proofs.Candidate.supported q
  have hself : hardWallEnergy a (explicitHardMeasure q) = quadraticWeightedEnergy 0 (explicitHardMeasure q) := by
    have ht := hardWallEnergy_eq a ν
    exact ht.2.trans (ite_eq_left (ht.1.mpr hs))
  have hmin : quadraticWeightedEnergy 0 (explicitHardMeasure q) = gaussianMinimum (hardHalfPlane a) := by
    apply le_antisymm
    · apply le_iInf
      intro τ
      have ht := hardWallEnergy_eq a τ
      by_cases hs' : (τ : Measure ℂ).support ⊆ hardHalfPlane a
      · simpa only [ite_eq_left hs', ← hself, ← ht.2.trans (ite_eq_left (ht.1.mpr hs'))] using hm.2 τ
      · exact (ite_eq_right hs').symm ▸ le_top
    · exact (iInf_le _ ν).trans (le_of_eq (ite_eq_left hs))
  exact ⟨hmin, by rw [← hmin, ← hself]; exact he _ hm⟩

end ConstrainedGinibre.Stage6.Proofs.Minimum
end
