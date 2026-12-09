module

public import ConstrainedGinibre.Stage2.Frozen.BoundaryShape
import all ConstrainedGinibre.Stage2.Proofs.Boundary
public import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! Length of the regularised boundary, including both logarithmic junctions. -/

set_option autoImplicit false
open Set
open Filter
open scoped ENNReal Topology ContDiff
namespace ConstrainedGinibre
noncomputable section

private theorem joinIntervals {F : Type*} [PseudoMetricSpace F] {f : ℝ → F} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (h₁ : BoundedVariationOn f (Icc a b))
    (h₂ : BoundedVariationOn f (Icc b c)) : BoundedVariationOn f (Icc a c) := by
  have h := eVariationOn.Icc_add_Icc f (s := univ) hab hbc (mem_univ b)
  simp only [univ_inter] at h
  change eVariationOn f (Icc a c) ≠ ⊤
  rw [← h]
  exact ENNReal.add_ne_top.mpr ⟨h₁,h₂⟩

private theorem byDistances {F : Type*} [PseudoMetricSpace F] {s : Set ℝ}
    {f g : ℝ → ℝ} {h : ℝ → F} (hf : BoundedVariationOn f s) (hg : BoundedVariationOn g s)
    (bound : ∀ x y, dist (h x) (h y) ≤ dist (f x) (f y) + dist (g x) (g y)) :
    BoundedVariationOn h s := by
  apply ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf,hg⟩)
  apply iSup_le
  rintro ⟨n,u,hu,hs⟩
  calc
    _ ≤ ∑ i ∈ Finset.range n, (edist (f (u (i+1))) (f (u i)) +
          edist (g (u (i+1))) (g (u i))) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [edist_dist, ENNReal.ofReal_add (dist_nonneg) (dist_nonneg)] using
        ENNReal.ofReal_le_ofReal (bound (u (i+1)) (u i))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (eVariationOn.sum_le hu hs) (eVariationOn.sum_le hu hs)

private theorem bvSub {f g : ℝ → ℝ} {s : Set ℝ} (hf : BoundedVariationOn f s)
    (hg : BoundedVariationOn g s) : BoundedVariationOn (f-g) s :=
  byDistances hf hg (fun _ _ => dist_sub_sub_le ..)

private theorem monotoneLength {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : MonotoneOn f (Icc a b)) : BoundedVariationOn f (Icc a b) := by
  simpa using h.locallyBoundedVariationOn a b (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)

private theorem antitoneLength {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : AntitoneOn f (Icc a b)) : BoundedVariationOn f (Icc a b) := by
  have hn := monotoneLength hab h.neg
  simpa [Function.comp_def] using (isometry_neg (G := ℝ)).lipschitzWith.comp_boundedVariationOn hn

private theorem compMono {f g : ℝ → ℝ} {s t : Set ℝ} (hf : BoundedVariationOn f s)
    (hg : MonotoneOn g t) (hm : MapsTo g t s) : BoundedVariationOn (f ∘ g) t :=
  ne_top_of_le_ne_top hf (eVariationOn.comp_le_of_monotoneOn f g hg hm)

private theorem compAnti {f g : ℝ → ℝ} {s t : Set ℝ} (hf : BoundedVariationOn f s)
    (hg : AntitoneOn g t) (hm : MapsTo g t s) : BoundedVariationOn (f ∘ g) t :=
  ne_top_of_le_ne_top hf (eVariationOn.comp_le_of_antitoneOn f g hg hm)

private theorem mulLogLength : BoundedVariationOn (fun x : ℝ => x * Real.log x) (Icc (-1) 1) := by
  let f := fun x : ℝ => x * Real.log x
  have h₀ := (Real.exp_pos (-1)).le
  have h₁ : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hp : BoundedVariationOn f (Icc 0 1) :=
    joinIntervals h₀ h₁ (antitoneLength h₀ Real.mul_log_strictAntiOn.antitoneOn)
      (monotoneLength h₁ (Real.mul_log_strictMonoOn.monotoneOn.mono Icc_subset_Ici_self))
  have hr : BoundedVariationOn (f ∘ Neg.neg) (Icc (-1) 0) :=
    compAnti hp (fun _ _ _ _ h => neg_le_neg h) (fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  have hn := (isometry_neg (G := ℝ)).lipschitzWith.comp_boundedVariationOn hr
  apply joinIntervals (by norm_num : (-1:ℝ) ≤ 0) zero_le_one _ hp
  simpa [Function.comp_def, f, Real.log_neg_eq_log] using hn

private theorem sinCompLength {f : ℝ → ℝ} (hf : BoundedVariationOn f (Icc (-1) 1)) :
    BoundedVariationOn (f ∘ Real.sin) (Icc (-Real.pi) Real.pi) := by
  have maps (s : Set ℝ) : MapsTo Real.sin s (Icc (-1) 1) :=
    fun x _ => ⟨Real.neg_one_le_sin x,Real.sin_le_one x⟩
  have hpi := Real.pi_pos
  have hl : AntitoneOn Real.sin (Icc (-Real.pi) (-(Real.pi/2))) := by
    intro x hx y hy hxy
    have hm {u : ℝ} (hu : u ∈ Icc (-Real.pi) (-(Real.pi/2))) :
        -Real.pi-u ∈ Icc (-(Real.pi/2)) (Real.pi/2) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h := Real.monotoneOn_sin (hm hy) (hm hx) (by linarith : -Real.pi-y ≤ -Real.pi-x)
    simpa [Real.sin_sub,Real.sin_neg] using h
  have hr : AntitoneOn Real.sin (Icc (Real.pi/2) Real.pi) := by
    intro x hx y hy hxy
    have hm {u : ℝ} (hu : u ∈ Icc (Real.pi/2) Real.pi) :
        Real.pi-u ∈ Icc (-(Real.pi/2)) (Real.pi/2) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    simpa using Real.monotoneOn_sin (hm hy) (hm hx) (by linarith : Real.pi-y ≤ Real.pi-x)
  apply joinIntervals (b := Real.pi/2) (by linarith) (by linarith) _ (compAnti hf hr (maps _))
  exact joinIntervals (by linarith) (by linarith) (compAnti hf hl (maps _))
    (compMono hf Real.monotoneOn_sin (maps _))

/-- The two boundary arcs together have finite length over a full period. -/
private theorem boundaryLength (p : MixedWall) :
    BoundedVariationOn (boundaryPoint p) (Icc (-Real.pi) Real.pi) := by
  let J := Icc (-Real.pi) Real.pi
  have idLength := BoundedVariationOn.id_Icc (-Real.pi) Real.pi
  have hs : BoundedVariationOn Real.sin J := Real.lipschitzWith_sin.comp_boundedVariationOn idLength
  have shifted (c : ℝ) (hc : |c| ≤ Real.pi) (f : ℝ → ℝ) (hf : BoundedVariationOn f (Icc (-1) 1)) :
      BoundedVariationOn (fun v : ℝ => f (Real.sin ((v+c)/2))) J := by
    apply compMono (sinCompLength hf) (g := fun v : ℝ => (v+c)/2)
    · intro x _ y _ h; dsimp; linarith
    · intro v hv; obtain ⟨hl,hr⟩ := hv; obtain ⟨hc₁,hc₂⟩ := abs_le.mp hc
      exact ⟨by dsimp; linarith, by dsimp; linarith⟩
  have angle : |(p.angle:ℝ)| ≤ Real.pi := by rw [abs_of_pos p.angle.property.1]; exact p.angle.property.2.le
  have identity := BoundedVariationOn.id_Icc (-1:ℝ) 1
  have a := shifted p.angle angle id identity
  have b := shifted (-p.angle) (by simpa using angle) id identity
  have al := shifted p.angle angle _ mulLogLength
  have bl := shifted (-p.angle) (by simpa using angle) _ mulLogLength
  have constBV (c : ℝ) : BoundedVariationOn (fun _ : ℝ => c) J := by
    exact (LipschitzWith.const c).comp_boundedVariationOn idLength
  have hj : BoundedVariationOn (junctionTerm p.angle) J := by
    have h := (constBV (-2)).mul (bvSub (al.mul b) (a.mul bl))
    convert h using 1
    funext v
    simpa only [id_eq,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,sub_eq_add_neg] using
      Stage2.Proofs.Boundary.junction_eq p.angle v
  have hy : BoundedVariationOn (boundaryY p) J :=
    (constBV p.radius).mul (bvSub ((constBV _).mul hs) ((constBV _).mul hj))
  have hxPos := antitoneLength Real.pi_pos.le (boundary_shape p).1.antitoneOn
  have hxNeg : BoundedVariationOn ((boundaryX p) ∘ Neg.neg) (Icc (-Real.pi) 0) :=
    compAnti hxPos (fun _ _ _ _ h => neg_le_neg h) (fun x hx => ⟨by linarith [hx.2],by linarith [hx.1]⟩)
  have hx : BoundedVariationOn (boundaryX p) J := by
    apply joinIntervals (by linarith [Real.pi_pos] : -Real.pi ≤ 0) Real.pi_pos.le _ hxPos
    convert hxNeg using 1
    funext v
    simp [boundaryX]
  apply byDistances hx hy
  intro x y
  simpa [dist_eq_norm,Real.norm_eq_abs,boundaryPoint] using
    Complex.norm_le_abs_re_add_abs_im (boundaryPoint p x - boundaryPoint p y)

private theorem boundarySmooth (p : MixedWall) {v : ℝ} (hv : Real.cos v ≠ Real.cos p.angle) :
    ContDiffAt ℝ ∞ (boundaryPoint p) v := by
  have hd := sub_ne_zero.mpr hv
  rw [Real.cos_sub_cos] at hd
  have hn : Real.sin ((v+(p.angle:ℝ))/2) ≠ 0 := fun h => hd (by simp [h])
  have hm : Real.sin ((v-(p.angle:ℝ))/2) ≠ 0 := fun h => hd (by simp [h])
  have hθ : ∀ᶠ y in 𝓝 v, Real.cos y ≠ Real.cos p.angle := Real.continuous_cos.continuousAt.eventually_ne hv
  have hx : ContDiffAt ℝ ∞ (boundaryX p) v := by
    rcases lt_or_gt_of_ne hv with h | h
    · apply (show ContDiffAt ℝ ∞ (fun y : ℝ => (p.wall:ℝ)+p.radius*((1-p.strength)*(Real.cos y-Real.cos p.angle)+p.strength*0)) v by fun_prop).congr_of_eventuallyEq
      filter_upwards [Real.continuous_cos.continuousAt.eventually_lt_const h] with y hy
      simp [boundaryX, max_eq_right (sub_nonpos.mpr hy.le)]
    · apply (show ContDiffAt ℝ ∞ (fun y : ℝ => (p.wall:ℝ)+p.radius*((1-p.strength)*(Real.cos y-Real.cos p.angle)+p.strength*(Real.cos y-Real.cos p.angle))) v by fun_prop).congr_of_eventuallyEq
      filter_upwards [Real.continuous_cos.continuousAt.eventually_const_lt h] with y hy
      simp [boundaryX, max_eq_left (sub_nonneg.mpr hy.le)]
  have hj : ContDiffAt ℝ ∞ (junctionTerm p.angle) v := by
    apply (show ContDiffAt ℝ ∞ (fun y : ℝ => (Real.cos y - Real.cos p.angle) *
      Real.log (Real.sin ((y+p.angle)/2) / Real.sin ((y-p.angle)/2))) v by
        fun_prop (disch := first | exact hm | exact div_ne_zero hn hm | norm_num)).congr_of_eventuallyEq
    filter_upwards [hθ] with y hy
    simp [junctionTerm,hy,Real.log_abs]
  have hy : ContDiffAt ℝ ∞ (boundaryY p) v := by unfold boundaryY; fun_prop
  have he : boundaryPoint p = fun y => (boundaryX p y:ℂ) + (boundaryY p y:ℂ)*Complex.I := by
    funext y; exact (Complex.re_add_im _).symm
  rw [he]
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp v hx).add ((Complex.ofRealCLM.contDiff.contDiffAt.comp v hy).mul contDiffAt_const)

/-- Away from the two junctions the boundary is smooth. Its full parametrisation is rectifiable. -/
public theorem regularisedBoundary_smooth_rectifiable (p : MixedWall) :
    (∀ v : ℝ, Real.cos v ≠ Real.cos p.angle → ContDiffAt ℝ ∞ (boundaryPoint p) v) ∧
      BoundedVariationOn (boundaryPoint p) (Icc (-Real.pi) Real.pi) :=
  ⟨fun _ hv => boundarySmooth p hv, boundaryLength p⟩

end
end ConstrainedGinibre
