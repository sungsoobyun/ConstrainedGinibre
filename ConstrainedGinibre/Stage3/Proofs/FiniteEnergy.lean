module

public import ConstrainedGinibre.Stage3.Definitions
public import ConstrainedGinibre.Stage3.Proofs.Density
public import ConstrainedGinibre.Stage3.Proofs.Energy
public import ConstrainedGinibre.Stage3.Proofs.Field
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Tactic

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage3.Proofs.FiniteEnergy

open Density Energy Metric

theorem density_domination (p : MixedWall) : regularisedMeasure p ≤
    ((densityBound p : ℝ≥0∞)*ENNReal.ofReal (1/Real.pi)) • (volume : Measure ℂ) := by
  rw [← smul_smul]
  exact (density_sandwich p).2.trans (by gcongr; exact Measure.restrict_le_self)

theorem bounded_difference_integral (p : MixedWall) {g : ℂ → ℝ≥0∞} (hg : Measurable g)
    (hi : (∫⁻ x, g x) < ⊤) :
    (∫⁻ x : ℂ × ℂ, g (x.1-x.2) ∂(regularisedMeasure p).prod (regularisedMeasure p)) < ⊤ := by
  let μ := regularisedMeasure p
  haveI : IsFiniteMeasure μ := (regularisedMeasure_density_support p).2.1
  let A := (densityBound p : ℝ≥0∞)*ENNReal.ofReal (1/Real.pi)
  have hA : A < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  change (∫⁻ x : ℂ × ℂ, g (x.1-x.2) ∂μ.prod μ) < ⊤
  rw [lintegral_prod _ (show AEMeasurable (fun x : ℂ × ℂ => g (x.1-x.2)) (μ.prod μ) from (hg.comp (measurable_fst.sub measurable_snd)).aemeasurable)]
  calc
    _ ≤ ∫⁻ _ : ℂ, A * (∫⁻ w, g w) ∂μ := by
      apply lintegral_mono
      intro z
      calc
        _ ≤ ∫⁻ w, g (z-w) ∂(A • volume) := lintegral_mono' (density_domination p) le_rfl
        _ = _ := by
          rw [lintegral_smul_measure]
          congr 1
          exact (volume.measurePreserving_sub_left z).lintegral_comp hg
    _ < _ := by rw [lintegral_const]; exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hA hi) (measure_lt_top _ _)


theorem regularisedEnergy_finite (p : MixedWall) :
    quadraticWeightedEnergy (wallPenalty p.time p.wall) (regularisedMeasure p) < ⊤ := by
  let μ := regularisedMeasure p
  let Q := quadraticField (wallPenalty p.time p.wall)
  have hm := regularisedMeasure_density_support p
  haveI : IsFiniteMeasure μ := hm.2.1
  obtain ⟨R,hR,hB⟩ := (compact_region p).isBounded.exists_pos_norm_le
  have hq : Continuous Q := (Field.regularisedQ_regular p.time p.wall).2.1.continuous
  obtain ⟨B,hB'⟩ := (compact_region p).bddAbove_image hq.continuousOn
  let S := ball (0:ℂ) (2*R+1)
  let g := S.indicator (fun z : ℂ => ‖z‖⁻¹)
  have hg : Measurable g := Measurable.indicator (by fun_prop) isOpen_ball.measurableSet
  have hi : Integrable g volume := by
    apply (integrable_indicator_iff isOpen_ball.measurableSet).2
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1) (by simp) (by simp) _ (by fun_prop)
    exact ae_of_all _ fun x => by simp [Real.rpow_neg_one,abs_of_nonneg]
  have hg0 (x : ℂ) : 0 ≤ g x := indicator_nonneg (fun _ _ => by positivity) _
  have hfin := bounded_difference_integral p (ENNReal.measurable_ofReal.comp hg)
    (show (∫⁻ x, ENNReal.ofReal (g x)) < ⊤ by
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hg0)]; exact ENNReal.ofReal_lt_top)
  have hS : ∀ᵐ x ∂μ, x ∈ filledRegion p := by rw [← hm.2.2.1]; exact Measure.support_mem_ae
  have hdiag : ∀ᵐ x ∂μ.prod μ, x.1 ≠ x.2 := by
    apply (Measure.ae_prod_iff_ae_ae (by measurability)).2
    apply ae_of_all
    intro z
    rw [ae_iff]
    apply hm.2.2.2.1
    simpa [normalisedArea,eq_comm]
  have hleft := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hS
  have hright := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hS
  apply lt_of_le_of_lt (b := ∫⁻ x : ℂ × ℂ, ENNReal.ofReal (g (x.1-x.2)) + ENNReal.ofReal B ∂μ.prod μ)
  · apply lintegral_mono_ae
    filter_upwards [hdiag,hleft,hright] with x hx ha hb
    have hn : 0 < ‖x.1-x.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    have hs : x.1-x.2 ∈ S := by
      change x.1-x.2 ∈ ball 0 (2*R+1)
      rw [mem_ball_zero_iff]
      linarith [norm_sub_le x.1 x.2,hB _ ha,hB _ hb]
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hn)
    rw [Real.log_inv] at hlog
    have hq1 := hB' (mem_image_of_mem Q ha)
    have hq2 := hB' (mem_image_of_mem Q hb)
    rw [weightedPairKernel, pair_off (wallPenalty p.time p.wall) hx, ← EReal.coe_add, EReal.real_coe_toENNReal]
    apply (ENNReal.ofReal_le_ofReal (q := g (x.1-x.2)+B) ?_).trans ENNReal.ofReal_add_le
    rw [show g (x.1-x.2) = ‖x.1-x.2‖⁻¹ from indicator_of_mem hs _]
    change -Real.log _ + (Q _ + Q _)/2 ≤ _
    linarith
  · rw [lintegral_add_right _ measurable_const]
    apply ENNReal.add_lt_top.mpr
    refine ⟨hfin,?_⟩
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

end ConstrainedGinibre.Stage3.Proofs.FiniteEnergy
end
