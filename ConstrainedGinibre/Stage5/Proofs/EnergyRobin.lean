module

public import ConstrainedGinibre.Stage5.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage5.Proofs.Candidate
public import ConstrainedGinibre.Stage5.Frozen.HardLogPotentialSpec

open ConstrainedGinibre.Conditional

/-! Stage 5. EnergyRobin. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage5.Proofs.EnergyRobin

theorem integral_log (q : QParam) (z : ℂ) :
    (∫ w, Candidate.logReal (z,w) ∂explicitHardMeasure q) = hardLogPotential q z := by
  let μ := explicitHardMeasure q
  have hp : Measurable (fun w => Candidate.pos (z,w)) := Candidate.pos_cont.measurable.comp (measurable_const.prodMk measurable_id)
  have hn : Measurable (fun w => Candidate.neg (z,w)) := Candidate.neg_cont.measurable.comp (measurable_const.prodMk measurable_id)
  obtain ⟨hP,hN,_⟩ := (hardLogPotential_spec q).2 z
  have h₁ := ae_lt_top hp hP.ne
  have h₂ := ae_lt_top hn hN.ne
  simp_rw [Candidate.log_real_split]
  rw [integral_sub ((integrable_toReal_iff hp.aemeasurable (h₁.mono fun _ h => h.ne)).mpr hP.ne)
      ((integrable_toReal_iff hn.aemeasurable (h₂.mono fun _ h => h.ne)).mpr hN.ne),
    integral_toReal hp.aemeasurable h₁,integral_toReal hn.aemeasurable h₂]
  rfl

theorem hard_energy_robin (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) (q : QParam) (ℓ : ℝ) (hℓ : IsHardRobin q ℓ) :
    (hardWallEnergy (qWall q) (explicitHardMeasure q) : EReal) =
      (((ℓ + ∫ z : ℂ, ‖z‖ ^ 2 ∂explicitHardMeasure q) / 2 : ℝ) : EReal) := by
  let ν : ProbabilityMeasure ℂ := ⟨explicitHardMeasure q,sliceLimit_decomposition q ▸ sliceLimit_mass ap kernel weyl removal q⟩
  haveI := Candidate.finite q
  have hk := Candidate.data q
  rw [show (hardWallEnergy (qWall q) (explicitHardMeasure q) : EReal) = _ from
    Candidate.inside_energy (qWall q) ν (Candidate.supported q) hk.1 hk.2 (Candidate.moment_integrable q)]
  apply congrArg ((↑) : ℝ → EReal)
  have hf := (hardLogPotential_spec q).1
  have hU := Stage4.Proofs.SignedEnergy.integrable_compact hf (Candidate.compactSupport q) Measure.support_mem_ae
  have hEL : (∫ z, hardEffectivePotential q z ∂explicitHardMeasure q) = ℓ := by
    have he : (fun z => hardEffectivePotential q z) =ᵐ[explicitHardMeasure q] fun _ => ℓ :=
      Filter.mem_of_superset Measure.support_mem_ae fun z hz => hℓ.1 z hz
    rw [integral_congr_ae he]
    haveI : IsProbabilityMeasure (explicitHardMeasure q) := ν.property
    simp
  simp only [hardEffectivePotential] at hEL
  rw [integral_add (hU.const_mul 2) (Candidate.moment_integrable q),integral_const_mul] at hEL
  have hm : (ν : Measure ℂ) = explicitHardMeasure q := rfl
  rw [hm, integral_prod _ hk.2]
  simp_rw [integral_log q]
  linarith

end ConstrainedGinibre.Stage5.Proofs.EnergyRobin
end
