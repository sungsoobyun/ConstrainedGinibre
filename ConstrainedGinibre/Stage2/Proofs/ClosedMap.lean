module

public import ConstrainedGinibre.Stage2.Definitions
public import ConstrainedGinibre.Stage2.Frozen.ExteriorMapConformal
public import ConstrainedGinibre.Stage2.Frozen.ExteriorMapTrace
public import ConstrainedGinibre.Stage2.Proofs.Growth
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Tactic

open ConstrainedGinibre.Conditional

/-! Proofs for the ClosedMap results of Stage 2. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre.Stage2.Proofs.ClosedMap

private def boundaryIncl (u : Circle) : closedExterior := ⟨u,(Circle.norm_coe u).ge⟩

private theorem boundary_value (p : MixedWall) (u : Circle) :
    closedExteriorMap p (boundaryIncl u) = boundaryPoint p (Complex.arg u) := by
  rw [← exteriorMap_trace]
  congr 1
  apply Subtype.ext
  change (u:ℂ) = circleMap 0 1 (u:ℂ).arg
  simpa only [Circle.norm_coe] using (circleMap_zero_norm_arg (u:ℂ)).symm

private theorem split_point (w : closedExterior) :
    (∃ u : openExterior, w = ⟨(u:ℂ),(show 1 < ‖(u:ℂ)‖ from u.property).le⟩) ∨
    ∃ u : Circle, w = boundaryIncl u := by
  have hw : 1 ≤ ‖(w:ℂ)‖ := w.property
  rcases hw.eq_or_lt with h|h
  · exact Or.inr ⟨⟨(w:ℂ),mem_sphere_zero_iff_norm.mpr h.symm⟩,rfl⟩
  · exact Or.inl ⟨⟨(w:ℂ),h⟩,rfl⟩

private theorem proper (p : MixedWall) : IsProperMap (closedExteriorMap p) := by
  obtain ⟨C,_,hC⟩ := Growth.bound p
  have hcl : IsClosed closedExterior := isClosed_le continuous_const continuous_norm
  have hlim := tendsto_norm_cocompact_atTop.comp hcl.isClosedEmbedding_subtypeVal.tendsto_cocompact
  apply isProperMap_iff_tendsto_cocompact.mpr
  refine ⟨(schwarz_extension p).2.1,?_⟩
  rw [← Metric.cobounded_eq_cocompact (α := ℂ),← tendsto_norm_atTop_iff_cobounded]
  have hR : 0 < p.radius := angularRadius_pos _ _
  apply tendsto_atTop.mpr
  intro M
  have hN := hlim.eventually_ge_atTop (max 2 ((M+C)/p.radius))
  filter_upwards [hN] with w hw
  change max 2 ((M+C)/p.radius) ≤ ‖(w:ℂ)‖ at hw
  have hE : (w:ℂ) ∈ openExterior := lt_of_lt_of_le (by norm_num : (1:ℝ)<2) ((le_max_left ..).trans hw)
  let u : openExterior := ⟨(w:ℂ),hE⟩
  have he : closedExteriorMap p w = exteriorMap p u := ((schwarz_extension p).2.2 u).2
  have h := norm_sub_le (exteriorMap p u) (exteriorMap p u-(p.radius:ℂ)*(u:ℂ))
  rw [sub_sub_cancel,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR] at h
  have hh := (div_le_iff₀ hR).mp ((le_max_right ..).trans hw)
  change M ≤ ‖closedExteriorMap p w‖
  rw [he]
  have hcu := hC u
  change M+C ≤ ‖(u:ℂ)‖*p.radius at hh
  linarith only [h,hcu,hh]

theorem closedExteriorMap_homeomorph (ap : AnnularArgumentPrinciple) (p : MixedWall) :
    ∃ e : (↥closedExterior) ≃ₜ {z : ℂ // z ∉ interior (filledRegion p)},
      ∀ w : closedExterior, (e w : ℂ) = closedExteriorMap p w := by
  classical
  let F := closedExteriorMap p
  let γ := fun u : Circle => boundaryPoint p (Complex.arg u)
  have hj : Function.Injective γ := (boundary_geometry p).1.injective
  have hr : range γ = frontier (filledRegion p) := (boundary_geometry p).2.1
  have hC := (boundary_geometry p).2.2.1.isClosed
  have hF := (exteriorMap_conformal ap p).1
  have hi (u : openExterior) :
      F ⟨(u:ℂ),(show 1 < ‖(u:ℂ)‖ from u.property).le⟩ = exteriorMap p u :=
    ((schwarz_extension p).2.2 u).2
  have hb (u : Circle) : F (boundaryIncl u) = γ u := boundary_value p u
  have hm (u : Circle) : γ u ∈ frontier (filledRegion p) := hr ▸ mem_range_self u
  have inj : Function.Injective F := by
    intro x y h
    rcases split_point x with ⟨u,rfl⟩|⟨u,rfl⟩ <;> rcases split_point y with ⟨v,rfl⟩|⟨v,rfl⟩
    · rw [hi,hi] at h
      exact Subtype.ext (hF.injOn u.property v.property h)
    · rw [hi,hb] at h
      have hout : exteriorMap p u ∉ filledRegion p := hF.mapsTo u.property
      exact False.elim (hout (h.symm ▸ hC.frontier_subset (hm v)))
    · rw [hb,hi] at h
      have hout : exteriorMap p v ∉ filledRegion p := hF.mapsTo v.property
      exact False.elim (hout (h ▸ hC.frontier_subset (hm u)))
    · rw [hb,hb] at h
      exact congrArg boundaryIncl (hj h)
  have hRange : range F = {z : ℂ | z ∉ interior (filledRegion p)} := by
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      rcases split_point w with ⟨u,rfl⟩|⟨u,rfl⟩
      · rw [Set.mem_ofPred_eq,hi]
        exact fun h => hF.mapsTo u.property (interior_subset h)
      · rw [Set.mem_ofPred_eq,hb]
        exact (hm u).2
    · intro hz
      by_cases hmz : z ∈ filledRegion p
      · have hz' : z ∈ frontier (filledRegion p) := ⟨subset_closure hmz,hz⟩
        obtain ⟨u,hu⟩ := hr.symm ▸ hz'
        exact ⟨boundaryIncl u,(hb u).trans hu⟩
      · obtain ⟨u,hu,he⟩ := hF.surjOn hmz
        exact ⟨⟨u,(show 1 < ‖u‖ from hu).le⟩,(hi ⟨u,hu⟩).trans he⟩
  have hf : Topology.IsClosedEmbedding F :=
    Topology.IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
      ⟨(schwarz_extension p).2.1,inj,(proper p).isClosedMap⟩
  exact ⟨hf.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hRange),fun _ => rfl⟩

end ConstrainedGinibre.Stage2.Proofs.ClosedMap
end
