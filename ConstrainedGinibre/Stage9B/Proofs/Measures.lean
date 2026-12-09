module

public import ConstrainedGinibre.Stage9
public import Mathlib.Tactic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import ConstrainedGinibre.Stage3.Proofs.Density

open ConstrainedGinibre.Conditional

/-! Stage 9B. Measures. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre.Stage9B.Proofs.Measures

theorem hard_wall_equilibrium_support (ap : AnnularArgumentPrinciple)
    (kernel : CauchyDensityPrinciple) (weyl : DbarWeylPrinciple)
    (removal : ContinuousRemovalPrinciple) (newton : NewtonianDensityPrinciple)
    (frostman : QuadraticFrostmanPrinciple) (uniq : ClosedGaussianUniquenessPrinciple)
    (q : QParam) (μ : Measure ℂ) (hμ : IsHardWallEquilibrium (qWall q) μ) :
    μ.support = closure (hardBulk q) ∪
      {z : ℂ | z.re = qWall q ∧ |z.im| ≤ peakHeight q} := by
  have ha := qWall_strictMono_bijOn.2.mapsTo (mem_univ q)
  obtain ⟨p,hp,_,_,_,_,hid,_⟩ := constrainedEquilibrium_mixed ap kernel weyl removal newton frostman uniq _ ha
  have hq := qWall_strictMono_bijOn.1.injective hp
  subst p
  rw [(hid μ).mp hμ,explicitHardMeasure,Measure.support_add,(singularSupport_extension q).1]
  congr 1
  apply Subset.antisymm
  · exact Measure.support_restrict_subset.trans inter_subset_left
  · apply closure_minimal _ Measure.isClosed_support
    have hs := Measure.interior_inter_support (μ:=normalisedArea) (s:=hardBulk q)
    simpa only [(hardBulk_slice q).1.interior_eq, Measure.support_eq_univ, inter_univ] using hs

theorem regularisedQ_tendsto_hardWallPotential (a : ℝ) (z : ℂ) :
    Tendsto (fun t : Ici (0 : ℝ) => (regularisedQ t a z : EReal))
      atTop (𝓝 (hardWallPotential a z)) := by
  have hn : z.re^2 + z.im^2 = ‖z‖^2 := by rw [Complex.sq_norm,Complex.normSq_apply];ring
  by_cases hz : z.re < a
  · rw [hardWallPotential,ite_eq_right (show z ∉ hardHalfPlane a from not_le.mpr hz)]
    apply EReal.tendsto_coe_nhds_top_iff.mpr
    simp_rw [regularisedQ_formula,ite_eq_left hz]
    exact tendsto_atTop_add_const_left _ _ (((tendsto_Ici_atTop (a:= (0:ℝ))).mp tendsto_id).atTop_mul_const (sq_pos_of_pos (sub_pos.mpr hz)))
  · rw [hardWallPotential,ite_eq_left (show z ∈ hardHalfPlane a from le_of_not_gt hz)]
    simp_rw [regularisedQ_formula,ite_eq_right hz,add_zero,hn]
    exact tendsto_const_nhds

end ConstrainedGinibre.Stage9B.Proofs.Measures
end
