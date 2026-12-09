module

public import ConstrainedGinibre.Stage4.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage4.Proofs.WeakEquilibrium
public import ConstrainedGinibre.Stage4.Frozen.HardSliceRegular
public import ConstrainedGinibre.Stage4.Frozen.SliceLimitMass
public import ConstrainedGinibre.Stage4.Frozen.FixedWallRegularisedFamily
public import ConstrainedGinibre.Stage4.Frozen.FixedWallCommonCompact
public import ConstrainedGinibre.Stage4.Frozen.CompactEnergyLimits
public import ConstrainedGinibre.Stage4.Frozen.HardWallEnergyEq
public import ConstrainedGinibre.Stage4.Frozen.RegularisedEnergyLeHard
public import ConstrainedGinibre.Stage4.Frozen.SliceLimitDecomposition
public import ConstrainedGinibre.Stage4.Frozen.SliceLimitEnergyLtTop
public import ConstrainedGinibre.Stage4.Frozen.HardWallMinimiserUnique

open ConstrainedGinibre.Conditional

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage4.Proofs.Minimum

theorem sliceLimit_minimises (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple)
    (newton : NewtonianDensityPrinciple) (frostman : QuadraticFrostmanPrinciple)
    (q : QParam) :
    IsHardWallEquilibrium (qWall q) (sliceLimit q) ∧
    ∀ ν : ProbabilityMeasure ℂ, hardWallEnergy (qWall q) (sliceLimit q) ≤
      hardWallEnergy (qWall q) (ν : Measure ℂ) := by
  let μ : ProbabilityMeasure ℂ := ⟨_,sliceLimit_mass ap kernel weyl removal q⟩
  obtain ⟨m,hm⟩ := fixedWall_regularised_family ap kernel weyl removal q
  have hw := WeakEquilibrium.weak_tracked q μ rfl m hm
  obtain ⟨K,hK,hμ,hmK⟩ := fixedWall_common_compact q m hm
  have hl := (compactEnergy_limits m μ hw K hK hμ hmK).2.2.2
  have hs := (hardSlice_regular q).2.2.2.2.2.2
  have hzero := (hardWallEnergy_eq (qWall q) μ).1.mpr hs
  have he := (hardWallEnergy_eq (qWall q) μ).2
  rw [ite_eq_left hzero] at he
  have hmin (ν : ProbabilityMeasure ℂ) : hardWallEnergy (qWall q) (sliceLimit q) ≤ hardWallEnergy (qWall q) (ν : Measure ℂ) := by
    change hardWallEnergy (qWall q) (μ : Measure ℂ) ≤ _
    rw [he]
    apply hl.trans
    apply liminf_le_of_frequently_le'
    apply Eventually.frequently
    filter_upwards [hm] with t ht
    obtain ⟨h,heq⟩ := ht
    rw [heq]
    exact regularised_energy_le_hard ap kernel weyl removal newton frostman ⟨t,⟨qWall q,h⟩⟩ ν
  exact ⟨⟨μ.property,hmin⟩,hmin⟩

theorem constrainedEquilibrium_mixed (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple)
    (newton : NewtonianDensityPrinciple) (frostman : QuadraticFrostmanPrinciple)
    (uniq : ClosedGaussianUniquenessPrinciple) (a : ℝ) (ha : a ∈ Ioo (-1 : ℝ) (Real.sqrt 2)) :
    ∃ q : QParam, qWall q = a ∧
      IsProbabilityMeasure (explicitHardMeasure q) ∧ (explicitHardMeasure q).support ⊆ hardHalfPlane a ∧
      hardWallEnergy a (explicitHardMeasure q) < ⊤ ∧
      (∃! μ : Measure ℂ, IsHardWallEquilibrium a μ) ∧
      (∀ μ : Measure ℂ, IsHardWallEquilibrium a μ ↔ μ = explicitHardMeasure q) ∧
      explicitHardMeasure q = normalisedArea.restrict (hardBulk q) +
        Measure.map (Complex.mk a)
          ((volume : Measure ℝ).withDensity (fun y => ENNReal.ofReal (wallDensity q y))) := by
  obtain ⟨q,_,rfl⟩ := qWall_strictMono_bijOn.2.surjOn ha
  have he := sliceLimit_decomposition q
  have hμ := (sliceLimit_minimises ap kernel weyl removal newton frostman q).1
  have hfin := sliceLimit_energy_lt_top q
  have hs := (hardSlice_regular q).2.2.2.2.2.2
  rw [he] at hμ hfin hs
  let μ : ProbabilityMeasure ℂ := ⟨_,hμ.1⟩
  have hequiv (η : Measure ℂ) : IsHardWallEquilibrium (qWall q) η ↔ η = explicitHardMeasure q := by
    refine ⟨fun hη => ?_,fun h => h ▸ hμ⟩
    let ν : ProbabilityMeasure ℂ := ⟨η,hη.1⟩
    exact congrArg (fun η : ProbabilityMeasure ℂ => (η : Measure ℂ))
      (hardWall_minimiser_unique uniq (qWall q) ⟨μ,hfin⟩ ν μ hη hμ)
  exact ⟨q,rfl,hμ.1,hs,hfin,⟨_,hμ,fun η hη => (hequiv η).mp hη⟩,hequiv,rfl⟩

end ConstrainedGinibre.Stage4.Proofs.Minimum
end
