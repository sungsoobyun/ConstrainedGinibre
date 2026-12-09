module

public import ConstrainedGinibre.Frozen.QParam
public import ConstrainedGinibre.Frozen.ContactHeight
public import ConstrainedGinibre.Frozen.Height
public import ConstrainedGinibre.Frozen.ContinuousHeight
public import ConstrainedGinibre.Frozen.HeightEndpointsContact
public import ConstrainedGinibre.Frozen.ExistsUniqueCriticalPoint
public import ConstrainedGinibre.Frozen.PeakPoint
public import ConstrainedGinibre.Frozen.PeakHeight

/-! Proofs for the Maximum part of stage 1. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre.Proofs.Maximum

open ConstrainedGinibre.Proofs.HeightCalculus (strictAntiOn_deriv_height)

local notation "Y" => fun q : QParam =>
  IccExtend (by norm_num : (-1 : ℝ) ≤ 1) (height q)

theorem peakPoint_spec (q : QParam) (m : Ioo (-1 : ℝ) (q : ℝ)) :
    deriv (Y q) (m : ℝ) = 0 ↔ m = peakPoint q := by
  have h := (existsUnique_criticalPoint q).exists.choose_spec
  exact ⟨fun ht => (existsUnique_criticalPoint q).unique ht h, fun ht => ht ▸ h⟩

theorem height_at_peak (q : QParam) :
    StrictMonoOn (Y q) (Icc (-1) (peakPoint q : ℝ)) ∧
    StrictAntiOn (Y q) (Icc (peakPoint q : ℝ) (q : ℝ)) ∧
    contactHeight q < peakHeight q ∧
    ∀ u ∈ Icc (-1 : ℝ) (q : ℝ), u ≠ (peakPoint q : ℝ) → (Y q) u < peakHeight q := by
  have hm := (peakPoint q).property
  have hz := (peakPoint_spec q (peakPoint q)).2 rfl
  have hcont : Continuous (Y q) := continuous_IccExtend_iff.2 (continuous_height q)
  have hL : StrictMonoOn (Y q) (Icc (-1) (peakPoint q : ℝ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn
    intro u hu
    rw [interior_Icc] at hu
    rw [← hz]
    exact strictAntiOn_deriv_height q ⟨hu.1, hu.2.trans hm.2⟩ hm hu.2
  have hR : StrictAntiOn (Y q) (Icc (peakPoint q : ℝ) (q : ℝ)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn
    intro u hu
    rw [interior_Icc] at hu
    rw [← hz]
    exact strictAntiOn_deriv_height q hm ⟨hm.1.trans hu.1, hu.2⟩ hu.1
  refine ⟨hL, hR, ?_, ?_⟩
  · rw [← (height_endpoints_contact q).2.1]
    exact hR (left_mem_Icc.2 hm.2.le) (right_mem_Icc.2 hm.2.le) hm.2
  · intro u hu hn
    rcases lt_or_gt_of_ne hn with hl | hr
    · exact hL ⟨hu.1, hl.le⟩ (right_mem_Icc.2 hm.1.le) hl
    · exact hR (left_mem_Icc.2 hm.2.le) ⟨hr.le, hu.2⟩ hr

theorem existsUnique_lowerPreimage (q : QParam) (y : Icc (0 : ℝ) (peakHeight q)) :
    ∃! u : Icc (-1 : ℝ) (peakPoint q : ℝ), (Y q) (u : ℝ) = y := by
  have hc : Continuous (Y q) := continuous_IccExtend_iff.2 (continuous_height q)
  have hy : (y : ℝ) ∈ Icc ((Y q) (-1)) ((Y q) (peakPoint q)) := by
    rw [(height_endpoints_contact q).1]
    exact y.property
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc (peakPoint q).property.1.le hc.continuousOn hy
  exact ⟨⟨u, hu⟩, he, fun v hv =>
    Subtype.ext ((height_at_peak q).1.injOn v.property hu (hv.trans he.symm))⟩

theorem existsUnique_upperPreimage (q : QParam) (y : Icc (contactHeight q) (peakHeight q)) :
    ∃! u : Icc (peakPoint q : ℝ) (q : ℝ), (Y q) (u : ℝ) = y := by
  have hc : Continuous (Y q) := continuous_IccExtend_iff.2 (continuous_height q)
  have hy : (y : ℝ) ∈ Icc ((Y q) (q : ℝ)) ((Y q) (peakPoint q)) := by
    rw [(height_endpoints_contact q).2.1]
    exact y.property
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc' (peakPoint q).property.2.le hc.continuousOn hy
  exact ⟨⟨u, hu⟩, he, fun v hv =>
    Subtype.ext ((height_at_peak q).2.1.injOn v.property hu (hv.trans he.symm))⟩

end ConstrainedGinibre.Proofs.Maximum
end
