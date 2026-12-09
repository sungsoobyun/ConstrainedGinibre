module

public import ConstrainedGinibre.Stage5.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage5.Proofs.Candidate

open ConstrainedGinibre.Conditional

/-! Stage 5. Dilation. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage5.Proofs.Dilation

theorem hard_dilation_energy (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) (q : QParam) (v : ℝ) (hv : 0 < v) :
    (hardWallEnergy (qWall q) (Measure.map (hardDilation (qWall q) v) (explicitHardMeasure q)) : EReal) =
      (hardWallEnergy (qWall q) (explicitHardMeasure q) : EReal) +
        ((-Real.log v + ∫ z : ℂ, (‖hardDilation (qWall q) v z‖ ^ 2 - ‖z‖ ^ 2)
          ∂explicitHardMeasure q : ℝ) : EReal) := by
  let μ := explicitHardMeasure q
  let a := qWall q
  let T := hardDilation a v
  haveI : IsProbabilityMeasure μ := by dsimp [μ]; rw [← sliceLimit_decomposition]; exact sliceLimit_mass ap kernel weyl removal q
  let ν : ProbabilityMeasure ℂ := ⟨μ,inferInstance⟩
  have hT : Continuous T := by change Continuous (fun z : ℂ => (a:ℂ)+(v:ℂ)*(z-(a:ℂ))); fun_prop
  let η := ν.map T
  have hη : (η : Measure ℂ) = Measure.map T μ := rfl
  have hηp : (η : Measure ℂ).prod η = Measure.map (Prod.map T T) (μ.prod μ) := by
    rw [hη,Measure.map_prod_map _ _ hT.measurable hT.measurable]
  have hm : Measurable (Prod.map T T) := hT.measurable.prodMap hT.measurable
  have hmK : hardHalfPlane a ∈ ae μ := Filter.mem_of_superset Measure.support_mem_ae (Candidate.supported q)
  have hs : (η : Measure ℂ).support ⊆ hardHalfPlane a := by
    apply Measure.support_subset_of_isClosed (hardHalfPlane_admissible _).1
    change ∀ᵐ z ∂(η : Measure ℂ), z ∈ hardHalfPlane a
    rw [hη]
    apply (ae_map_iff (p := fun z => z ∈ hardHalfPlane a) hT.measurable.aemeasurable (hardHalfPlane_admissible a).1.measurableSet).2
    filter_upwards [hmK] with z hz
    change a ≤ (hardDilation a v z).re
    change a ≤ z.re at hz
    simp [hardDilation,Complex.mul_re]; nlinarith [mul_nonneg hv.le (sub_nonneg.mpr hz)]
  have hd := (Candidate.data q).1
  have hl := (Candidate.data q).2
  have hinj : Function.Injective T := by
    intro z w he
    have : (v:ℂ)*(z-(a:ℂ)) = (v:ℂ)*(w-(a:ℂ)) := add_left_cancel he
    exact sub_left_injective (mul_left_cancel₀ (by exact_mod_cast hv.ne' : (v:ℂ) ≠ 0) this)
  have hd' : ∀ᵐ b ∂(η : Measure ℂ).prod η, b.1 ≠ b.2 := by
    rw [hηp,ae_map_iff hm.aemeasurable (by measurability)]
    exact hd.mono fun b hb => hinj.ne hb
  have he : (Candidate.logReal ∘ Prod.map T T) =ᵐ[μ.prod μ] fun b => Candidate.logReal b - Real.log v := by
    filter_upwards [hd] with b hb
    have heq : T b.1 - T b.2 = (v : ℂ)*(b.1-b.2) := by dsimp [T,hardDilation]; ring
    change (planeLogKernel (T b.1) (T b.2)).toReal = (planeLogKernel b.1 b.2).toReal - Real.log v
    simp only [Stage3.Proofs.Energy.pair_off 0 (hinj.ne hb),
      Stage3.Proofs.Energy.pair_off 0 hb,EReal.toReal_coe,heq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hv,
      Real.log_mul hv.ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hb))]
    ring
  have hlm : Measurable Candidate.logReal := by unfold Candidate.logReal; exact measurable_ereal_toReal.comp Stage4.Proofs.SignedEnergy.log_cont.measurable
  have hl' : Integrable Candidate.logReal ((η : Measure ℂ).prod η) := by
    rw [hηp,integrable_map_measure hlm.aestronglyMeasurable hm.aemeasurable]
    exact (hl.sub (integrable_const _)).congr he.symm
  have hq' : Integrable (fun z => ‖T z‖^2) μ := Stage4.Proofs.SignedEnergy.integrable_compact
    (hT.norm.pow 2) (Candidate.compactSupport q) Measure.support_mem_ae
  have hqη : Integrable (fun z : ℂ => ‖z‖^2) (η : Measure ℂ) := by
    rw [hη,integrable_map_measure (by fun_prop) hT.measurable.aemeasurable]; exact hq'
  have hlog : (∫ b, Candidate.logReal b ∂(η : Measure ℂ).prod η) = (∫ b, Candidate.logReal b ∂μ.prod μ) - Real.log v := by
    rw [hηp,integral_map hm.aemeasurable hlm.aestronglyMeasurable]
    change (∫ b, (Candidate.logReal ∘ Prod.map T T) b ∂μ.prod μ) = _
    rw [integral_congr_ae he,integral_sub hl (integrable_const _)]
    simp [μ]
  change (hardWallEnergy a (η : Measure ℂ) : EReal) = (hardWallEnergy a (ν : Measure ℂ) : EReal) + _
  rw [Candidate.inside_energy a η hs hd' hl' hqη,Candidate.inside_energy a ν (Candidate.supported q) hd hl (Candidate.moment_integrable q),
    hlog, hη,integral_map hT.measurable.aemeasurable (by fun_prop), ← EReal.coe_add,
    integral_sub hq' (Candidate.moment_integrable q)]
  congr 1
  change _ = (∫ b, Candidate.logReal b ∂μ.prod μ) + (∫ z, ‖z‖^2 ∂μ) + (-Real.log v + ((∫ z, ‖T z‖^2 ∂μ) - ∫ z, ‖z‖^2 ∂μ))
  ring

end ConstrainedGinibre.Stage5.Proofs.Dilation
end
