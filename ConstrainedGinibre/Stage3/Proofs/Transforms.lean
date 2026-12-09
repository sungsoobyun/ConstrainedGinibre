module

public import ConstrainedGinibre.Stage3.Definitions
public import ConstrainedGinibre.Stage3.Proofs.Density
public import Mathlib.Tactic

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage3.Proofs.Transforms

open Density

theorem potential_parts {μ : Measure ℂ} {z : ℂ} {v : ℝ} (h : HasLogPotentialValue μ z (v : EReal)) :
    logPositiveMass μ z ≠ ⊤ ∧ logNegativeMass μ z ≠ ⊤ ∧
      v = (logPositiveMass μ z).toReal - (logNegativeMass μ z).toReal := by
  obtain ⟨ho, he⟩ := h
  have hn : logNegativeMass μ z ≠ ⊤ := by
    intro hn
    simp [hn] at he
  have hp : logPositiveMass μ z ≠ ⊤ := by
    intro hp
    rw [hp, ← EReal.coe_ennreal_toReal hn] at he
    simp at he
  refine ⟨hp, hn, ?_⟩
  rw [← EReal.coe_ennreal_toReal hp, ← EReal.coe_ennreal_toReal hn, ← EReal.coe_sub] at he
  exact_mod_cast he

theorem regularisedCauchy_spec (kernel : CauchyDensityPrinciple) (p : MixedWall) :
    (∀ z, HasCauchyValue (regularisedMeasure p) z (regularisedCauchy p z)) ∧
    Continuous (regularisedCauchy p) ∧
    HasWeakDbarOn (regularisedCauchy p) (fun z => ((regularisedDensity p z : ℝ) : ℂ)) univ := by
  obtain ⟨C, hc, hcont, hw⟩ := kernel.transform (regularisedDensity p) (density_data p)
  have he : C = regularisedCauchy p := funext fun z => (hc z).2.2
  subst C
  exact ⟨hc, hcont, hw⟩

theorem regularisedLogPotential_spec (newton : NewtonianDensityPrinciple) (p : MixedWall) :
    ContDiff ℝ 1 (regularisedLogPotential p) ∧ ∀ z : ℂ,
      logPositiveMass (regularisedMeasure p) z < ⊤ ∧ logNegativeMass (regularisedMeasure p) z < ⊤ ∧
      HasLogPotentialValue (regularisedMeasure p) z (regularisedLogPotential p z : EReal) ∧
      HasCauchyValue (regularisedMeasure p) z (regularisedCauchy p z) ∧
      ∀ h : ℂ, fderiv ℝ (regularisedLogPotential p) z h = -(regularisedCauchy p z * h).re := by
  obtain ⟨u, hu, hv, hd⟩ := newton.potential (regularisedDensity p) (density_data p)
  have h (z : ℂ) := potential_parts (hv z)
  have he : u = regularisedLogPotential p := funext fun z => (h z).2.2
  subst u
  refine ⟨hu, fun z => ?_⟩
  obtain ⟨c, hc, hd⟩ := hd z
  have hce : c = regularisedCauchy p z := hc.2.2
  subst c
  exact ⟨lt_top_iff_ne_top.mpr (h z).1, lt_top_iff_ne_top.mpr (h z).2.1, hv z, hc, hd⟩

end ConstrainedGinibre.Stage3.Proofs.Transforms
end
