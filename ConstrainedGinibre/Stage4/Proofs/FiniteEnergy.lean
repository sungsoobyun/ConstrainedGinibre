module

public import ConstrainedGinibre.Stage4.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage4.Proofs.SignedEnergy
public import ConstrainedGinibre.Stage4.Proofs.BallMass
public import ConstrainedGinibre.Stage4.Proofs.Comparison
public import ConstrainedGinibre.Stage4.Frozen.HardSliceRegular
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Layercake

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage4.Proofs.FiniteEnergy

theorem fibre_bound (q : QParam) (z : ℂ) :
    (∫⁻ w, (planeLogKernel z w).toENNReal ∂sliceLimit q) ≤ ENNReal.ofReal (8*qRadius q/Real.pi) := by
  let C := 8*qRadius q/Real.pi
  have hC : 0 ≤ C := div_nonneg (mul_nonneg (by norm_num) (ConstrainedGinibre.Proofs.Coordinates.qRadius_pos q).le) Real.pi_pos.le
  have hf : Continuous (fun w => (planeLogKernel z w).toENNReal) :=
    EReal.continuous_toENNReal.comp (SignedEnergy.log_cont.comp (continuous_const.prodMk continuous_id))
  rw [lintegral_eq_lintegral_measure_ofReal_le _ hf.aemeasurable]
  calc _ ≤ ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (C * Real.exp (-t)) := by
         apply setLIntegral_mono' measurableSet_Ioi
         intro t ht
         have ht' : 0 < t := ht
         have hr := Real.exp_pos (-t)
         refine (measure_mono (t := Metric.ball z (2*Real.exp (-t))) ?_).trans
           ((BallMass.limit_ball q z _ (by positivity)).trans (ENNReal.ofReal_le_ofReal (le_of_eq (by dsimp [C]; ring))))
         intro w hw
         change ENNReal.ofReal t ≤ (planeLogKernel z w).toENNReal at hw
         by_cases hz : z = w
         · subst w; exact Metric.mem_ball_self (by positivity)
         have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
         rw [Stage3.Proofs.Energy.pair_off 0 hz,EReal.real_coe_toENNReal] at hw
         have h := (ENNReal.ofReal_le_ofReal_iff'.mp hw).resolve_right ht'.not_ge
         have hdist : ‖z-w‖ ≤ Real.exp (-t) := by
           rw [← Real.exp_log hd]
           exact Real.exp_le_exp.mpr (by linarith)
         rw [Metric.mem_ball,dist_comm,dist_eq_norm]
         linarith
       _ = _ := by
         rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_neg_Ioi 0).const_mul C)
           (.of_forall fun t => mul_nonneg hC (Real.exp_pos _).le),integral_const_mul,
           integral_exp_neg_Ioi_zero,mul_one]

theorem sliceLimit_energy_lt_top (q : QParam) :
    hardWallEnergy (qWall q) (sliceLimit q) < ⊤ := by
  let μ := sliceLimit q
  obtain ⟨hfin,hK,hS⟩ := (hardSlice_regular q).2.2.2.2
  letI : IsFiniteMeasure μ := hfin
  have hmem : hardHalfPlane (qWall q) ∈ ae μ := Filter.mem_of_superset Measure.support_mem_ae hS
  have he : hardWallEnergy (qWall q) μ = quadraticWeightedEnergy 0 μ := by
    apply lintegral_congr_ae
    filter_upwards [SignedEnergy.prod_mem hmem] with v hv
    exact Comparison.inside_eq hv.1 hv.2
  rw [he]
  let f := fun v : ℂ × ℂ => (planeLogKernel v.1 v.2).toENNReal
  have hf : Continuous f := EReal.continuous_toENNReal.comp SignedEnergy.log_cont
  have hpos : (∫⁻ v, f v ∂μ.prod μ) < ⊤ := by
    rw [lintegral_prod _ hf.aemeasurable]
    refine lt_of_le_of_lt (lintegral_mono (g := fun _ => ENNReal.ofReal (8*qRadius q/Real.pi))
      (fun z => fibre_bound q z)) ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hi := SignedEnergy.integrable_compact SignedEnergy.av_cont (hK.prod hK)
    (SignedEnergy.prod_mem (μ := μ) Measure.support_mem_ae)
  have hfield := ofReal_integral_eq_lintegral_ofReal hi (.of_forall SignedEnergy.av_nonneg)
  change (∫⁻ v : ℂ × ℂ, (weightedPairKernel 0 v.1 v.2).toENNReal ∂μ.prod μ) < ⊤
  calc _ ≤ ∫⁻ v, f v + ENNReal.ofReal (SignedEnergy.avField v) ∂μ.prod μ := by
         apply lintegral_mono
         intro v
         exact le_trans (le_add_right le_rfl) (SignedEnergy.pair_sum v).le
       _ < ⊤ := by
         rw [lintegral_add_left hf.measurable,← hfield]
         exact ENNReal.add_lt_top.mpr ⟨hpos,ENNReal.ofReal_lt_top⟩

end ConstrainedGinibre.Stage4.Proofs.FiniteEnergy
end
