module

public import ConstrainedGinibre.Stage3.Definitions
public import ConstrainedGinibre.Stage3.Proofs.Interfaces
public import ConstrainedGinibre.Stage3.Proofs.WeakCalculus
public import ConstrainedGinibre.Stage3.Proofs.Gluing
public import ConstrainedGinibre.Stage3.Proofs.Wall
public import ConstrainedGinibre.Stage3.Proofs.Transforms
public import Mathlib.Tactic

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage3.Proofs.Removal

open Interfaces WeakCalculus Gluing Wall Density Transforms

theorem local_data (ap : AnnularArgumentPrinciple) (p : MixedWall) {z : ℂ}
    (hz : z ∈ (mixedInterfaces p)ᶜ) :
    ContDiffAt ℝ 1 (piecewiseCauchy ap p) z ∧
    dbar (piecewiseCauchy ap p) z = ((regularisedDensity p z : ℝ):ℂ) := by
  have hs := (compact_region p).isClosed
  by_cases hi : z ∈ filledRegion p
  · have hn : z ∉ frontier (filledRegion p) := fun h => hz (Or.inl h)
    have ha : z.re ≠ p.wall := fun h => hz (Or.inr ⟨hi,h⟩)
    have hin : z ∈ interior (filledRegion p) := by
      by_contra h
      exact hn ⟨subset_closure hi, h⟩
    have he : piecewiseCauchy ap p =ᶠ[𝓝 z] wallDz p.time p.wall :=
      by
        filter_upwards [mem_interior_iff_mem_nhds.mp hin] with y hy
        exact (piecewiseCauchy_regular ap p).2.2.1 _ hy
    have h := affine_wall p.time p.wall z ha
    have hpos : 0 ≤ wallLaplacian p.time p.wall z := by
      have ht : 0 ≤ (p.time:ℝ) := p.time.property
      unfold wallLaplacian; split_ifs <;> linarith
    refine ⟨h.1.congr_of_eventuallyEq he, ?_⟩
    unfold dbar
    rw [he.fderiv_eq]
    simpa [dbar,regularisedDensity,hi,Real.coe_toNNReal _ hpos] using h.2
  · have h := (piecewiseCauchy_regular ap p).2.1 z hi
    exact ⟨((show AnalyticAt ℝ _ z from h.restrictScalars).contDiffAt), by simpa [regularisedDensity,hi] using holomorphic_dbar h.differentiableAt⟩


theorem piecewiseCauchy_weak_off_interfaces (ap : AnnularArgumentPrinciple) (p : MixedWall) :
    HasWeakDbarOn (piecewiseCauchy ap p) (fun z => ((regularisedDensity p z : ℝ) : ℂ))
      (mixedInterfaces p)ᶜ := by
  have ho := (mixedInterfaces_cover p).1.isClosed.isOpen_compl
  apply weak_classical ho (piecewiseCauchy_regular ap p).1 (fun z hz => (local_data ap p hz).1) _ (fun z hz => (local_data ap p hz).2)
  have hq := regularisedDensity_memLp p 1
  have hi := memLp_one_iff_integrable.mp hq
  exact (hi.smul_measure (c := ENNReal.ofReal (1/Real.pi)) ENNReal.ofReal_ne_top).integrableOn.locallyIntegrableOn

theorem cauchyDifference_entire (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) (p : MixedWall) :
    Differentiable ℂ (fun z => piecewiseCauchy ap p z - regularisedCauchy p z) := by
  obtain ⟨hk,hcover,_⟩ := mixedInterfaces_cover p
  have hf := (piecewiseCauchy_regular ap p).1
  obtain ⟨_,hg,hg'⟩ := regularisedCauchy_spec kernel p
  apply removal.extend _ _ hk hcover (hf.sub hg)
  apply weyl.holomorphic _ _ hk.isClosed.isOpen_compl (hf.sub hg).continuousOn
  exact weak_difference hk.isClosed.isOpen_compl hf hg (piecewiseCauchy_weak_off_interfaces ap p) hg'

end ConstrainedGinibre.Stage3.Proofs.Removal
end
