module

public import ConstrainedGinibre.Stage4.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage4.Frozen.SliceLimitMass
public import ConstrainedGinibre.Stage4.Frozen.SliceLimitDecomposition
public import ConstrainedGinibre.Stage4.Frozen.HardSliceRegular
public import ConstrainedGinibre.Stage4.Frozen.HardSliceIntegral
public import ConstrainedGinibre.Stage4.Frozen.FixedWallSliceIntegralTendsto
public import ConstrainedGinibre.Stage4.Frozen.FixedWallEquilibriaIff
public import ConstrainedGinibre.Stage4.Frozen.FixedWallRegularisedFamily
public import ConstrainedGinibre.Stage4.Frozen.WallDensityEndpoints
public import ConstrainedGinibre.Stage4.Frozen.WallDensityRegular
public import ConstrainedGinibre.Stage4.Proofs.Fubini

open ConstrainedGinibre.Conditional

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage4.Proofs.WeakEquilibrium

theorem weak_tracked (q : QParam) (ν : ProbabilityMeasure ℂ) (he : (ν : Measure ℂ) = sliceLimit q)
    (m : Ici (0 : ℝ) → ProbabilityMeasure ℂ) (hm : TracksRegularised (qWall q) m) :
    Tendsto m atTop (𝓝 ν) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro φ
  rw [he,(hardSlice_integral q φ).2]
  exact fixedWall_slice_integral_tendsto q m hm φ

theorem explicit_integral (q : QParam) (φ : BoundedContinuousFunction ℂ ℝ) :
    (∫ z, φ z ∂explicitHardMeasure q) = (∫ z in hardBulk q, φ z ∂normalisedArea) +
      ∫ y in Icc (-peakHeight q) (peakHeight q), φ (Complex.mk (qWall q) y) * wallDensity q y := by
  letI : IsFiniteMeasure (explicitHardMeasure q) := sliceLimit_decomposition q ▸ (hardSlice_regular q).2.2.2.2.1
  letI := isFiniteMeasure_of_le (explicitHardMeasure q) (show normalisedArea.restrict (hardBulk q) ≤ _ from fun s => by rw [explicitHardMeasure,Measure.add_apply]; exact le_add_right le_rfl)
  letI := isFiniteMeasure_of_le (explicitHardMeasure q) (show wallPart q ≤ _ from fun s => by rw [explicitHardMeasure,Measure.add_apply]; exact le_add_left le_rfl)
  rw [explicitHardMeasure,integral_add_measure (φ.integrable _) (φ.integrable _)]
  congr 1
  have hmk : Continuous (Complex.mk (qWall q)) := Fubini.continuous_mk continuous_const continuous_id
  rw [wallPart,integral_map hmk.measurable.aemeasurable φ.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (μ := volume) (f := fun y => ENNReal.ofReal (wallDensity q y)) (ENNReal.measurable_ofReal.comp (wallDensity_regular q).1)
      (.of_forall fun _ => ENNReal.ofReal_lt_top) (fun y => φ (Complex.mk (qWall q) y)),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      have h : peakHeight q ≤ |y| := by
        by_contra! hh
        exact hy (abs_lt.mp hh |> fun ⟨h₁,h₂⟩ => ⟨h₁.le,h₂.le⟩)
      rw [(wallDensity_endpoints q).2.2 y h,mul_zero])]
  apply integral_congr_ae
  exact .of_forall fun y => by simp [ENNReal.toReal_ofReal ((wallDensity_regular q).2.1 y),mul_comm]

theorem regularisedEquilibrium_tendsto_hard (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple)
    (newton : NewtonianDensityPrinciple) (frostman : QuadraticFrostmanPrinciple)
    (a : ℝ) (ha : a ∈ Ioo (-1 : ℝ) (Real.sqrt 2)) :
    ∃ (q : QParam) (ν : ProbabilityMeasure ℂ), qWall q = a ∧
      (ν : Measure ℂ) = sliceLimit q ∧ (ν : Measure ℂ) = explicitHardMeasure q ∧
      (∃ m : Ici (0 : ℝ) → ProbabilityMeasure ℂ,
        ∀ᶠ t in atTop, IsQuadraticEquilibrium (wallPenalty t a) (m t : Measure ℂ)) ∧
      ∀ m : Ici (0 : ℝ) → ProbabilityMeasure ℂ,
        (∀ᶠ t in atTop, IsQuadraticEquilibrium (wallPenalty t a) (m t : Measure ℂ)) →
        Tendsto m atTop (𝓝 ν) ∧ ∀ φ : BoundedContinuousFunction ℂ ℝ,
          Tendsto (fun t => ∫ z, φ z ∂(m t : Measure ℂ)) atTop
            (𝓝 ((∫ z in hardBulk q, φ z ∂normalisedArea) +
              ∫ y in Icc (-peakHeight q) (peakHeight q),
                φ (Complex.mk a y) * wallDensity q y)) := by
  obtain ⟨q,_,rfl⟩ := qWall_strictMono_bijOn.2.surjOn ha
  let ν : ProbabilityMeasure ℂ := ⟨_,sliceLimit_mass ap kernel weyl removal q⟩
  refine ⟨q,ν,rfl,rfl,sliceLimit_decomposition q,?_,?_⟩
  · obtain ⟨m,hm⟩ := fixedWall_regularised_family ap kernel weyl removal q
    exact ⟨m,(fixedWall_equilibria_iff ap kernel weyl removal newton frostman q m).mpr hm⟩
  · intro m hm
    have hw := weak_tracked q ν rfl m ((fixedWall_equilibria_iff ap kernel weyl removal newton frostman q m).mp hm)
    refine ⟨hw,fun φ => ?_⟩
    have he := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw φ
    rw [show (ν : Measure ℂ) = sliceLimit q from rfl,sliceLimit_decomposition q,explicit_integral] at he
    exact he

end ConstrainedGinibre.Stage4.Proofs.WeakEquilibrium
end
