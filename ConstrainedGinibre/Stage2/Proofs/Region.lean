module

public import ConstrainedGinibre.Stage2.Definitions
public import ConstrainedGinibre.Stage2.Frozen.BoundaryShape
public import ConstrainedGinibre.Stage2.Frozen.BoundaryRegularity
public import ConstrainedGinibre.Stage2.Frozen.BoundaryEndpointsContact
public import Mathlib.Tactic

/-! Proofs for the Region results of Stage 2. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre.Stage2.Proofs.Region

def left (p : MixedWall) := boundaryX p Real.pi
def right (p : MixedWall) := boundaryX p 0

theorem width (p : MixedWall) : left p < right p :=
  (boundary_shape p).1 (left_mem_Icc.mpr Real.pi_pos.le) (right_mem_Icc.mpr Real.pi_pos.le) Real.pi_pos

def xrange (p : MixedWall) (v : Angle) : Icc (left p) (right p) :=
  ⟨boundaryX p v, (boundary_shape p).1.antitoneOn v.property (right_mem_Icc.mpr Real.pi_pos.le) v.property.2,
    (boundary_shape p).1.antitoneOn (left_mem_Icc.mpr Real.pi_pos.le) v.property v.property.1⟩

theorem xrange_bijective (p : MixedWall) : Function.Bijective (xrange p) := by
  constructor
  · intro x y h
    exact Subtype.ext ((boundary_shape p).1.injOn x.property y.property (congrArg Subtype.val h))
  · intro x
    obtain ⟨v,hv,he⟩ := intermediate_value_Icc' Real.pi_pos.le (boundary_regularity p).1.continuousOn x.property
    exact ⟨⟨v,hv⟩,Subtype.ext he⟩

def coordEquiv (p : MixedWall) : Angle ≃ₜ Icc (left p) (right p) :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (xrange p) (xrange_bijective p))
    (((boundary_regularity p).1.comp continuous_subtypeVal).subtype_mk _)

def upper (p : MixedWall) (x : ℝ) := boundaryY p
  ((coordEquiv p).symm (projIcc (left p) (right p) (width p).le x))

theorem continuous_upper (p : MixedWall) : Continuous (upper p) :=
  (boundary_regularity p).2.1.comp (continuous_subtypeVal.comp
    ((coordEquiv p).symm.continuous.comp continuous_projIcc))

theorem upper_at (p : MixedWall) {v : ℝ} (hv : v ∈ Icc 0 Real.pi) :
    upper p (boundaryX p v) = boundaryY p v := by
  let t : Angle := ⟨v,hv⟩
  have he : projIcc (left p) (right p) (width p).le (boundaryX p v) = coordEquiv p t := by
    exact Subtype.ext (congrArg Subtype.val (projIcc_of_mem (width p).le (xrange p t).property))
  unfold upper
  rw [he,Homeomorph.symm_apply_apply]

theorem upper_left (p : MixedWall) : upper p (left p) = 0 :=
  (upper_at p (right_mem_Icc.mpr Real.pi_pos.le)).trans (boundary_endpoints_contact p).2.2.2.1

theorem upper_right (p : MixedWall) : upper p (right p) = 0 :=
  (upper_at p (left_mem_Icc.mpr Real.pi_pos.le)).trans (boundary_endpoints_contact p).2.2.1

theorem mem_filled (p : MixedWall) (z : ℂ) : z ∈ filledRegion p ↔
    z.re ∈ Icc (left p) (right p) ∧ |z.im| ≤ upper p z.re := by
  constructor
  · rintro ⟨v,hv,hx,hy⟩
    rw [hx,upper_at p hv]
    exact ⟨(xrange p ⟨v,hv⟩).property,hy⟩
  · rintro ⟨hx,hy⟩
    obtain ⟨v,hv⟩ := (xrange_bijective p).2 ⟨z.re,hx⟩
    have he : boundaryX p v = z.re := congrArg Subtype.val hv
    exact ⟨v,v.property,he.symm,by simpa only [← he,upper_at p v.property] using hy⟩

def strip (p : MixedWall) := {z : ℂ | z.re ∈ Ioo (left p) (right p) ∧ |z.im| < upper p z.re}

theorem interior_eq (p : MixedWall) : interior (filledRegion p) = strip p := by
  apply le_antisymm
  · intro z hz
    have hz' := (mem_filled p z).mp (interior_subset hz)
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
    have hδ : 0 < ε/2 := by positivity
    have ht (s : ℝ) (hs : |s| = ε/2) :
        |z.im+s| ≤ upper p z.re := by
      let zz := z+(s:ℂ)*Complex.I
      have hdist : dist zz z = ε/2 := by simp [zz,dist_eq_norm,norm_mul,hs]
      have H := (mem_filled p zz).mp (hball (by rw [Metric.mem_ball,hdist]; linarith))
      simpa [zz] using H.2
    have hplus := ht (ε/2) (abs_of_pos hδ)
    have hminus := ht (-(ε/2)) (by rw [abs_neg,abs_of_pos hδ])
    have hstrict : |z.im| < upper p z.re := abs_lt.mpr ⟨by linarith [neg_le_abs (z.im+ -(ε/2))],
      by linarith [le_abs_self (z.im+ε/2)]⟩
    refine ⟨⟨lt_of_le_of_ne hz'.1.1 ?_,lt_of_le_of_ne hz'.1.2 ?_⟩,hstrict⟩
    · intro h
      rw [← h,upper_left] at hstrict
      exact (abs_nonneg _).not_gt hstrict
    · intro h
      rw [h,upper_right] at hstrict
      exact (abs_nonneg _).not_gt hstrict
  · have ho : IsOpen (strip p) := (isOpen_Ioo.preimage Complex.continuous_re).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) ((continuous_upper p).comp Complex.continuous_re))
    exact interior_maximal (fun z hz => (mem_filled p z).mpr ⟨Ioo_subset_Icc_self hz.1,hz.2.le⟩) ho

def fillMap (p : MixedWall) (s : ℝ × ℝ) : ℂ :=
  ⟨boundaryX p s.1, s.2 * boundaryY p s.1⟩

private theorem continuous_fill (p : MixedWall) : Continuous (fillMap p) := by
  have hc := boundary_regularity p
  have hX := hc.1
  have hY := hc.2.1
  have he (s : ℝ × ℝ) : fillMap p s = (boundaryX p s.1:ℂ) + (s.2*boundaryY p s.1:ℝ)*Complex.I :=
    (Complex.re_add_im _).symm
  simp_rw [show fillMap p = _ from funext he]
  fun_prop

private theorem y_nonneg (p : MixedWall) {v : ℝ} (hv : v ∈ Icc 0 Real.pi) : 0 ≤ boundaryY p v := by
  rcases hv.1.eq_or_lt with h|h
  · rw [← h,(boundary_endpoints_contact p).2.2.1]
  rcases hv.2.eq_or_lt with h'|h'
  · rw [h',(boundary_endpoints_contact p).2.2.2.1]
  exact ((boundary_shape p).2 v ⟨h,h'⟩).1.le.trans ((boundary_shape p).2 v ⟨h,h'⟩).2

theorem image_closed (p : MixedWall) :
    fillMap p '' ((Icc 0 Real.pi) ×ˢ Icc (-1:ℝ) 1) = filledRegion p := by
  ext z
  constructor
  · rintro ⟨⟨v,s⟩,⟨hv,hs⟩,rfl⟩
    refine ⟨v,hv,rfl,?_⟩
    change |s * boundaryY p v| ≤ _
    rw [abs_mul,abs_of_nonneg (y_nonneg p hv)]
    exact mul_le_of_le_one_left (y_nonneg p hv) (abs_le.mpr hs)
  · rintro ⟨v,hv,hx,hy⟩
    refine ⟨(v,z.im/boundaryY p v),⟨hv,?_⟩,?_⟩
    · apply abs_le.mp
      by_cases h : boundaryY p v = 0
      · simp [h]
      · rw [abs_div,abs_of_nonneg (y_nonneg p hv),div_le_one (lt_of_le_of_ne (y_nonneg p hv) (Ne.symm h))]
        exact hy
    · apply Complex.ext hx.symm
      change z.im / boundaryY p v * boundaryY p v = z.im
      by_cases h : boundaryY p v = 0
      · simp [h] at hy ⊢
        exact hy.symm
      exact div_mul_cancel₀ _ h

theorem image_open (p : MixedWall) :
    fillMap p '' ((Ioo 0 Real.pi) ×ˢ Ioo (-1:ℝ) 1) = strip p := by
  ext z
  constructor
  · rintro ⟨⟨v,s⟩,⟨hv,hs⟩,rfl⟩
    have hy := ((boundary_shape p).2 v hv).1.trans_le ((boundary_shape p).2 v hv).2
    change _ ∈ Ioo _ _ ∧ |s*boundaryY p v| < upper p (boundaryX p v)
    rw [upper_at p (Ioo_subset_Icc_self hv), abs_mul,abs_of_pos hy]
    exact ⟨⟨(boundary_shape p).1 (Ioo_subset_Icc_self hv) (right_mem_Icc.mpr Real.pi_pos.le) hv.2,
      (boundary_shape p).1 (left_mem_Icc.mpr Real.pi_pos.le) (Ioo_subset_Icc_self hv) hv.1⟩,
      mul_lt_of_lt_one_left hy (abs_lt.mpr hs)⟩
  · rintro ⟨hx,hy⟩
    obtain ⟨v,hv⟩ := (xrange_bijective p).2 ⟨z.re,Ioo_subset_Icc_self hx⟩
    have he : boundaryX p v = z.re := congrArg Subtype.val hv
    rw [← he,upper_at p v.property] at hy
    have hY : 0 < boundaryY p v := (abs_nonneg _).trans_lt hy
    refine ⟨(v,z.im/boundaryY p v),⟨⟨lt_of_le_of_ne v.property.1 ?_,lt_of_le_of_ne v.property.2 ?_⟩,
      abs_lt.mp (by rw [abs_div,abs_of_pos hY,div_lt_one hY]; exact hy)⟩,Complex.ext he (div_mul_cancel₀ _ hY.ne')⟩
    · intro h
      change 0 = (v:ℝ) at h
      rw [← h,(boundary_endpoints_contact p).2.2.1] at hY
      exact lt_irrefl _ hY
    · intro h
      change (v:ℝ) = Real.pi at h
      rw [h,(boundary_endpoints_contact p).2.2.2.1] at hY
      exact lt_irrefl _ hY

theorem compact_filled (p : MixedWall) : IsCompact (filledRegion p) :=
  image_closed p ▸ (isCompact_Icc.prod isCompact_Icc).image (continuous_fill p)

theorem closure_interior (p : MixedWall) : filledRegion p = closure (interior (filledRegion p)) := by
  apply le_antisymm
  · rw [interior_eq,← image_open,← image_closed,← closure_Ioo Real.pi_pos.ne,← closure_Ioo (by norm_num : (-1:ℝ) ≠ 1),
      ← closure_prod_eq]
    exact image_closure_subset_closure_image (continuous_fill p)
  · exact closure_minimal interior_subset (compact_filled p).isClosed

theorem interior_connected (p : MixedWall) : IsConnected (interior (filledRegion p)) := by
  rw [interior_eq,← image_open]
  exact ((isConnected_Ioo Real.pi_pos).prod (isConnected_Ioo (by norm_num))).image _ (continuous_fill p).continuousOn

end ConstrainedGinibre.Stage2.Proofs.Region
end
