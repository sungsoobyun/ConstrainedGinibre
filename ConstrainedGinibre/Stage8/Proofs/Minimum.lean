module

public import ConstrainedGinibre.Stage8.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage8.Proofs.Potential

/-! Stage 8. Minimum. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre.Stage8.Proofs.Minimum

open Geometry

theorem regularisedEquilibrium_ellipse (ellipse : EllipseCauchyPrinciple)
    (newton : NewtonianDensityPrinciple) (frostman : QuadraticFrostmanPrinciple)
    (t : Ici (0 : ℝ)) (a : ℝ) (ha : Real.sqrt (1 + (regStrength t : ℝ)) ≤ a) :
    IsProbabilityMeasure (regEllipseMeasure t a) ∧
      (regEllipseMeasure t a).support =
        closedAxisEllipse (regEllipseCentre t a) (regEllipseXRadius t) (regEllipseYRadius t) ∧
      ∀ μ : Measure ℂ, IsQuadraticEquilibrium (wallPenalty t a) μ ↔ μ = regEllipseMeasure t a := by
  obtain ⟨hA,hB,_,_⟩ := axes t
  have hmass := Area.probability t a
  have hs := Area.support t a
  refine ⟨hmass,hs,?_⟩
  by_cases ht : 0 < (t:ℝ)
  · obtain ⟨u,k,hu,hlog,hin,hglob⟩ := Potential.regularisedEllipse_eulerLagrange ellipse newton t ht a ha
    apply Disk.strict_iff hmass
    apply frostman.sufficesForMinimum (wallPenalty t a) (regEllipseMeasure t a) u k
      (regularisedQ_regular t a).1 (quadraticField_growth _) hmass
      (hs ▸ Area.compact _ hA hB) (Density.energy_finite t a) hu hlog _ hglob
    simpa only [hs] using hin
  · have he : t = (⟨0,Set.mem_Ici.mpr le_rfl⟩ : Time) :=
      Subtype.ext (le_antisymm (le_of_not_gt ht) t.property)
    subst t
    obtain ⟨h0,hm⟩ := Geometry.regularisedEllipse_zero a
    rw [h0,hm]
    exact Disk.disk_minimum frostman 0 continuous_const (by simp)

end ConstrainedGinibre.Stage8.Proofs.Minimum
end
