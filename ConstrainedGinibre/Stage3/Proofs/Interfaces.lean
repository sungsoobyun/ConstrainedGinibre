module

public import ConstrainedGinibre.Stage3.Definitions
public import ConstrainedGinibre.Stage3.Proofs.Density
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Tactic

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage3.Proofs.Interfaces

open Density Metric MeasureTheory.Measure
open scoped MeasureTheory.Measure

theorem local_curve_cover (f : ℝ → ℂ) :
    CountableLipschitzCover (f '' {x | ∃ K : ℝ≥0, ∃ s ∈ 𝓝 x, LipschitzOnWith K f s}) := by
  classical
  let A := {q : ℚ × ℚ // (q.1:ℝ) ≤ q.2 ∧ ∃ K, LipschitzOnWith K f (Icc (q.1:ℝ) (q.2:ℝ))}
  let g (q : A) (t : ℝ) := f (AffineMap.lineMap (q.val.1:ℝ) (q.val.2:ℝ) t)
  have hseg (q : A) : AffineMap.lineMap (q.val.1:ℝ) (q.val.2:ℝ) '' Icc (0:ℝ) 1 =
      Icc (q.val.1:ℝ) (q.val.2:ℝ) := by rw [← segment_eq_image_lineMap, segment_eq_Icc q.property.1]
  have hl (q : A) : ∃ K, LipschitzOnWith K (g q) (Icc 0 1) := by
    obtain ⟨K,hK⟩ := q.property.2
    refine ⟨_, hK.comp (lipschitzWith_lineMap _ _).lipschitzOnWith ?_⟩
    rw [mapsTo_iff_image_subset,hseg]
  letI : Encodable A := Encodable.ofCountable A
  let γ (n : ℕ) := (Encodable.decode (α := A) n).elim (fun _ : ℝ => (0:ℂ)) g
  refine ⟨γ, fun n => ?_, ?_⟩
  · dsimp [γ]
    cases Encodable.decode (α := A) n with
    | none => exact ⟨_, (LipschitzWith.const _).lipschitzOnWith⟩
    | some q => exact hl q
  · rintro _ ⟨x,⟨K,s,hs,hK⟩,rfl⟩
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hs
    obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (show x-ε < x by linarith)
    obtain ⟨b,hb,hb'⟩ := exists_rat_btwn (show x < x+ε by linarith)
    have hI : Icc (a:ℝ) (b:ℝ) ⊆ s := by
      intro y hy
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2]
    let q : A := ⟨(a,b),ha'.le.trans hb.le, K,hK.mono hI⟩
    apply mem_iUnion.mpr
    refine ⟨Encodable.encode q, ?_⟩
    simp only [γ, Encodable.encodek, Option.elim_some]
    obtain ⟨t,ht,he⟩ := (hseg q).symm ▸ (show x ∈ Icc (q.val.1:ℝ) (q.val.2:ℝ) from ⟨ha'.le,hb.le⟩)
    exact ⟨t,ht,congrArg f he⟩

theorem boundary_smooth (p : MixedWall) {v : ℝ} (hv : Real.cos v ≠ Real.cos p.angle) :
    ContDiffAt ℝ 1 (boundaryPoint p) v := by
  have hd := sub_ne_zero.mpr hv
  rw [Real.cos_sub_cos] at hd
  have hn : Real.sin ((v+(p.angle:ℝ))/2) ≠ 0 := fun h => hd (by simp [h])
  have hm : Real.sin ((v-(p.angle:ℝ))/2) ≠ 0 := fun h => hd (by simp [h])
  have hθ : ∀ᶠ y in 𝓝 v, Real.cos y ≠ Real.cos p.angle := Real.continuous_cos.continuousAt.eventually_ne hv
  have hx : ContDiffAt ℝ 1 (boundaryX p) v := by
    rcases lt_or_gt_of_ne hv with h | h
    · apply (show ContDiffAt ℝ 1 (fun y : ℝ => (p.wall:ℝ)+p.radius*((1-p.strength)*(Real.cos y-Real.cos p.angle)+p.strength*0)) v by fun_prop).congr_of_eventuallyEq
      filter_upwards [Real.continuous_cos.continuousAt.eventually_lt_const h] with y hy
      simp [boundaryX, max_eq_right (sub_nonpos.mpr hy.le)]
    · apply (show ContDiffAt ℝ 1 (fun y : ℝ => (p.wall:ℝ)+p.radius*((1-p.strength)*(Real.cos y-Real.cos p.angle)+p.strength*(Real.cos y-Real.cos p.angle))) v by fun_prop).congr_of_eventuallyEq
      filter_upwards [Real.continuous_cos.continuousAt.eventually_const_lt h] with y hy
      simp [boundaryX, max_eq_left (sub_nonneg.mpr hy.le)]
  have hj : ContDiffAt ℝ 1 (junctionTerm p.angle) v := by
    apply (show ContDiffAt ℝ 1 (fun y : ℝ => (Real.cos y - Real.cos p.angle) *
      Real.log (Real.sin ((y+p.angle)/2) / Real.sin ((y-p.angle)/2))) v by
        fun_prop (disch := first | exact hm | exact div_ne_zero hn hm | norm_num)).congr_of_eventuallyEq
    filter_upwards [hθ] with y hy
    simp [junctionTerm,hy,Real.log_abs]
  have hy : ContDiffAt ℝ 1 (boundaryY p) v := by unfold boundaryY; fun_prop
  have he : boundaryPoint p = fun y => (boundaryX p y:ℂ) + (boundaryY p y:ℂ)*Complex.I := by
    funext y; exact (Complex.re_add_im _).symm
  rw [he]
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp v hx).add ((Complex.ofRealCLM.contDiff.contDiffAt.comp v hy).mul contDiffAt_const)

theorem cover_area_zero {S : Set ℂ} (h : CountableLipschitzCover S) : normalisedArea S = 0 := by
  obtain ⟨γ,hγ,hS⟩ := h
  suffices hv : (volume : Measure ℂ) S = 0 by simp [normalisedArea,hv]
  apply measure_mono_null hS (measure_iUnion_null fun n => ?_)
  obtain ⟨K,hK⟩ := hγ n
  have hd := hK.dimH_image_le.trans ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ)
  let H := (MeasureTheory.Measure.hausdorffMeasure (Module.finrank ℝ ℂ : ℝ) : Measure ℂ)
  rw [isAddLeftInvariant_eq_smul (volume : Measure ℂ) H, smul_apply]
  have h0 : H (γ n '' Icc 0 1) = 0 := by
    dsimp [H]
    rw [Complex.finrank_real_complex]
    exact hausdorffMeasure_of_dimH_lt (d := (2:ℝ≥0)) (hd.trans_lt (by norm_num))
  simp [h0]


theorem mixedInterfaces_cover (p : MixedWall) :
    IsCompact (mixedInterfaces p) ∧ CountableLipschitzCover (mixedInterfaces p) ∧
      normalisedArea (mixedInterfaces p) = 0 := by
  have hs := compact_region p
  have hk : IsCompact (mixedInterfaces p) :=
    (hs.of_isClosed_subset isClosed_frontier hs.isClosed.frontier_subset).union (hs.inter_right (isClosed_eq Complex.continuous_re continuous_const))
  let f (t : ℝ) : ℂ := (p.wall:ℝ) + t * Complex.I
  have hf (t : ℝ) : ContDiffAt ℝ 1 f t := contDiffAt_const.add (Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const)
  obtain ⟨γ,hγ,hb⟩ := local_curve_cover (boundaryPoint p)
  obtain ⟨η,hη,hv⟩ := local_curve_cover f
  have wall (z : ℂ) (h : z.re = p.wall) : z ∈ ⋃ n, η n '' Icc 0 1 := by
    apply hv
    exact ⟨z.im,(hf z.im).exists_lipschitzOnWith, by simpa [f, ← h] using Complex.re_add_im z⟩
  have hcover : CountableLipschitzCover (mixedInterfaces p) := by
    let family (n : ℕ) := Sum.elim γ η (Equiv.natSumNatEquivNat.symm n)
    refine ⟨family, fun n => ?_, ?_⟩
    · dsimp [family]
      cases Equiv.natSumNatEquivNat.symm n with
      | inl i => exact hγ i
      | inr i => exact hη i
    · have inc (z : ℂ) (hz : z ∈ (⋃ n, γ n '' Icc 0 1) ∪ (⋃ n, η n '' Icc 0 1)) :
          z ∈ ⋃ n, family n '' Icc 0 1 := by
        rcases hz with h | h
        · obtain ⟨n,hn⟩ := mem_iUnion.mp h
          exact mem_iUnion.mpr ⟨Equiv.natSumNatEquivNat (.inl n),by simpa [family] using hn⟩
        · obtain ⟨n,hn⟩ := mem_iUnion.mp h
          exact mem_iUnion.mpr ⟨Equiv.natSumNatEquivNat (.inr n),by simpa [family] using hn⟩
      intro z hz
      apply inc
      rcases hz with hz | hz
      · rw [← (boundary_geometry p).2.1] at hz
        obtain ⟨u,rfl⟩ := hz
        by_cases he : Real.cos (u:ℂ).arg = Real.cos p.angle
        · right; apply wall; simp [boundaryPoint,boundaryX,he]
        · left; exact hb ⟨_, (boundary_smooth p he).exists_lipschitzOnWith, rfl⟩
      · exact Or.inr (wall z hz.2)
  exact ⟨hk,hcover,cover_area_zero hcover⟩

end ConstrainedGinibre.Stage3.Proofs.Interfaces
end
