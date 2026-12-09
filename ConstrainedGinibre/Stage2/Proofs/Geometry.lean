module

public import ConstrainedGinibre.Stage2.Definitions
public import ConstrainedGinibre.Stage2.Proofs.Region
public import ConstrainedGinibre.Stage2.Proofs.Trace
public import Mathlib.Tactic

/-! Proofs for the Geometry results of Stage 2. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre.Stage2.Proofs.Geometry

open Region

private theorem point_cont (p : MixedWall) : Continuous (boundaryPoint p) := by
  have h₁ := (boundary_regularity p).1
  have h₂ := (boundary_regularity p).2.1
  unfold boundaryPoint
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

private theorem gamma_embedding (p : MixedWall) :
    Topology.IsEmbedding (fun z : Circle => boundaryPoint p (Complex.arg z)) := by
  let γ := fun z : Circle => boundaryPoint p (Complex.arg z)
  have hQ := isLocalHomeomorph_circleExp.isOpenMap.isQuotientMap Circle.exp.continuous Circle.exp_surjective
  have hc : Continuous γ := hQ.continuous_iff.mpr (by
    change Continuous (fun v : ℝ => boundaryPoint p (Complex.arg (Circle.exp v)))
    simpa only [Trace.point_exp] using point_cont p)
  apply (hc.isClosedEmbedding ?_).isEmbedding
  intro z w hzw
  let a := Complex.arg (z:ℂ)
  let b := Complex.arg (w:ℂ)
  have ha : |a| ∈ Icc 0 Real.pi := ⟨abs_nonneg _, abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩⟩
  have hb : |b| ∈ Icc 0 Real.pi := ⟨abs_nonneg _, abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩⟩
  have hX (t : ℝ) : boundaryX p |t| = boundaryX p t := by
    rcases le_total 0 t with h|h <;> simp [abs_of_nonneg,abs_of_nonpos,h,boundaryX]
  have hx : boundaryX p |a| = boundaryX p |b| := (hX a).trans ((congrArg Complex.re hzw).trans (hX b).symm)
  have hab := (boundary_shape p).1.injOn ha hb hx
  apply Circle.injective_arg
  change a = b
  rcases abs_eq_abs.mp hab with he | he
  · exact he
  · by_contra hn
    have han : a ≠ 0 := by intro h; apply hn; linarith
    have hπ : |a| < Real.pi := abs_lt.mpr ⟨Complex.neg_pi_lt_arg _,by linarith [show -Real.pi < b from Complex.neg_pi_lt_arg _]⟩
    have hpos := (boundary_shape p).2 |a| ⟨abs_pos.mpr han,hπ⟩
    have hy : boundaryY p a = boundaryY p b := congrArg Complex.im hzw
    have ho (t : ℝ) : boundaryY p (-t) = -boundaryY p t := congrArg Complex.im ((boundary_regularity p).2.2.2 t)
    have hb' : b = -a := by linarith
    rw [hb',ho] at hy
    have hz : boundaryY p a = 0 := by linarith
    rcases le_total 0 a with h|h
    · rw [abs_of_nonneg h,hz] at hpos
      linarith [hpos.1,hpos.2]
    · rw [abs_of_nonpos h,ho,hz,neg_zero] at hpos
      linarith [hpos.1,hpos.2]

theorem edge (p : MixedWall) (z : ℂ) : z ∈ frontier (filledRegion p) ↔
    z.re ∈ Icc (left p) (right p) ∧ |z.im| = upper p z.re := by
  rw [frontier, (compact_filled p).isClosed.closure_eq,mem_diff,mem_filled,interior_eq]
  change (_ ∧ _) ∧ ¬(_ ∧ _) ↔ _
  constructor
  · rintro ⟨⟨hx,hy⟩,hn⟩
    refine ⟨hx,hy.eq_of_not_lt ?_⟩
    intro h
    apply hn
    refine ⟨⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩,h⟩
    · intro he
      rw [← he,upper_left] at h
      exact (abs_nonneg _).not_gt h
    · intro he
      rw [he,upper_right] at h
      exact (abs_nonneg _).not_gt h
  · rintro ⟨hx,hy⟩
    exact ⟨⟨hx,hy.le⟩,fun h => hy.not_lt h.2⟩

private theorem front_range (p : MixedWall) :
    range (fun z : Circle => boundaryPoint p (Complex.arg z)) = frontier (filledRegion p) := by
  ext z
  rw [edge]
  have hpt {t : ℝ} (ht : t ∈ Icc 0 Real.pi) :
      |boundaryY p t| = upper p (boundaryX p t) := by
    rw [upper_at p ht,abs_of_nonneg]
    rcases ht.1.eq_or_lt with h|h
    · rw [← h,(boundary_endpoints_contact p).2.2.1]
    rcases ht.2.eq_or_lt with h'|h'
    · rw [h',(boundary_endpoints_contact p).2.2.2.1]
    exact ((boundary_shape p).2 t ⟨h,h'⟩).1.le.trans ((boundary_shape p).2 t ⟨h,h'⟩).2
  constructor
  · rintro ⟨w,rfl⟩
    let t := Complex.arg (w:ℂ)
    by_cases h : 0 ≤ t
    · have ht : t ∈ Icc 0 Real.pi := ⟨h,Complex.arg_le_pi _⟩
      exact ⟨(xrange p ⟨t,ht⟩).property,hpt ht⟩
    · have ht : -t ∈ Icc 0 Real.pi := ⟨by linarith,by linarith [show -Real.pi < t from Complex.neg_pi_lt_arg _]⟩
      have H := (boundary_regularity p).2.2.2 (-t)
      rw [neg_neg] at H
      change (boundaryPoint p t).re ∈ _ ∧ |(boundaryPoint p t).im| = upper p (boundaryPoint p t).re
      rw [H]
      simp only [Complex.star_def,Complex.conj_re,Complex.conj_im,abs_neg]
      exact ⟨(xrange p ⟨-t,ht⟩).property,hpt ht⟩
  · rintro ⟨hx,hy⟩
    obtain ⟨v,he⟩ := (xrange_bijective p).2 ⟨_,hx⟩
    have hv : boundaryX p v = z.re := congrArg Subtype.val he
    rw [← hv,upper_at p v.property] at hy
    rcases le_total 0 z.im with hs|hs
    · exact ⟨Circle.exp v,(Trace.point_exp p v).trans (Complex.ext hv (by change boundaryY p v = z.im; simpa [abs_of_nonneg hs] using hy.symm))⟩
    · refine ⟨Circle.exp (-v),(Trace.point_exp p _).trans ?_⟩
      rw [(boundary_regularity p).2.2.2]
      apply Complex.ext hv
      change -boundaryY p v = z.im
      rw [abs_of_nonpos hs] at hy
      linarith

private theorem vertical_image {A B : Set ℝ} (hA : IsConnected A) (hB : IsConnected B)
    (h : ℝ → ℝ) (hc : Continuous h) : IsConnected {z : ℂ | z.re ∈ A ∧ z.im - h z.re ∈ B} := by
  let f := fun q : ℝ × ℝ => (⟨q.1,h q.1+q.2⟩ : ℂ)
  have hf : Continuous f := by simp only [f,Complex.mk_eq_add_mul_I]; fun_prop
  have he : f '' (A ×ˢ B) = {z : ℂ | z.re ∈ A ∧ z.im - h z.re ∈ B} := by
    ext z
    constructor
    · rintro ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
      exact ⟨ha,by simpa [f] using hb⟩
    · rintro ⟨ha,hb⟩
      exact ⟨(z.re,z.im-h z.re),⟨ha,hb⟩,Complex.ext rfl (by dsimp [f]; ring)⟩
  rw [← he]
  exact (hA.prod hB).image _ hf.continuousOn

theorem exterior_connected (p : MixedWall) : IsConnected (filledRegion p)ᶜ := by
  let U := {z : ℂ | upper p z.re < z.im}
  let D := {z : ℂ | z.im < -upper p z.re}
  let L := {z : ℂ | z.re < left p}
  let R := {z : ℂ | right p < z.re}
  have hU : IsConnected U := by
    simpa [U,sub_pos] using vertical_image isConnected_univ (isConnected_Ioi (a := 0)) (upper p) (continuous_upper p)
  have hD : IsConnected D := by
    simpa only [D,mem_univ,true_and,mem_Iio, sub_neg] using vertical_image isConnected_univ (isConnected_Iio (a := 0)) (fun x => -upper p x) (continuous_upper p).neg
  have hL : IsConnected L := by
    simpa [L] using vertical_image (isConnected_Iio (a := left p)) (isConnected_univ (α := ℝ)) (fun _ => 0) continuous_const
  have hR : IsConnected R := by
    simpa [R] using vertical_image (isConnected_Ioi (a := right p)) (isConnected_univ (α := ℝ)) (fun _ => 0) continuous_const
  have hUL : IsConnected (U ∪ L) := IsConnected.union
    ⟨⟨left p - 1, upper p (left p-1)+1⟩,by change _ < _ ∧ _ < _; constructor <;> linarith⟩ hU hL
  have hULD : IsConnected (U ∪ L ∪ D) := IsConnected.union
    ⟨⟨left p-1,-upper p (left p-1)-1⟩,Or.inr (by change left p-1 < left p; linarith),
      by change -upper p (left p-1)-1 < -upper p (left p-1); linarith⟩ hUL hD
  have he : (filledRegion p)ᶜ = U ∪ L ∪ D ∪ R := by
    ext z
    simp only [mem_compl_iff,mem_filled,mem_union,mem_Icc,U,L,D,R,mem_setOf_eq,abs_le]
    grind
  rw [he]
  exact IsConnected.union
    ⟨⟨right p+1,upper p (right p+1)+1⟩,Or.inl (Or.inl (by
      change upper p (right p+1) < upper p (right p+1)+1; linarith)),
      by change right p < right p+1; linarith⟩ hULD hR

theorem boundary_geometry (p : MixedWall) :
    let γ := fun z : Circle => boundaryPoint p (Complex.arg z)
    Topology.IsEmbedding γ ∧ Set.range γ = frontier (filledRegion p) ∧
    IsCompact (filledRegion p) ∧ filledRegion p = closure (interior (filledRegion p)) ∧
    (interior (filledRegion p)).Nonempty ∧ IsConnected (interior (filledRegion p)) ∧
    IsConnected (filledRegion p)ᶜ := by
  exact ⟨gamma_embedding p,front_range p,compact_filled p,closure_interior p,
    (interior_connected p).nonempty,interior_connected p,exterior_connected p⟩

end ConstrainedGinibre.Stage2.Proofs.Geometry
end
