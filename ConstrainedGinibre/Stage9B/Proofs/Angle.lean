module

public import ConstrainedGinibre.Stage9
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage9B.Proofs.Slopes
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.RightAngle
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-! Stage 9B. Angle. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre.Stage9B.Proofs.Angle

open Stage7.Proofs.Geometry Stage7.Proofs.Tangents Slopes InnerProductGeometry
open scoped RealInnerProductSpace

theorem tangent_angle (q : QParam) (σ : ℝ) (hs : σ=1 ∨ σ= -1) {h : ℝ}
    (hh : 0<h) (hw : h<qRadius q*(1-(q:ℝ))) (hn : Stage7.Proofs.Tangents.slope q h < 0) :
    angle (deriv (freeBoundaryArc q σ) h) ((-σ) • Complex.I) =
      Real.arctan (1/(-Stage7.Proofs.Tangents.slope q h)) := by
  let v : ℂ := (-σ) • Complex.I
  let k := -Stage7.Proofs.Tangents.slope q h
  have hk : 0<k := neg_pos.mpr hn
  have hv : ‖v‖=1 := by rcases hs with rfl|rfl <;> simp [v]
  have ho : inner ℝ (k • v) (1:ℂ) = 0 := by
    rw [real_inner_smul_left,real_inner_smul_left]
    simp [real_inner_eq_re_inner ℂ, RCLike.inner_apply]
  have hx : k • v ≠ 0 := by
    intro hz
    have hn := congrArg norm hz
    simp [norm_smul,hv,abs_of_pos hk,hk.ne'] at hn
  have he : deriv (freeBoundaryArc q σ) h = k • v + 1 := by
    rw [(arc_derivative q σ hh hw).deriv]
    apply Complex.ext <;> simp [k,v,Complex.real_smul] <;> ring
  change angle _ v = _
  rw [he,angle_comm,← angle_smul_left_of_pos v _ hk,angle_add_eq_arctan_of_inner_eq_zero ho hx,
    norm_smul,hv,norm_one,Real.norm_eq_abs,abs_of_pos hk,mul_one]

theorem contact_angle_asymptotic (q : QParam) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    (fun h : ℝ => InnerProductGeometry.angle
      (deriv (freeBoundaryArc q σ) h) ((-σ) • Complex.I)) ~[𝓝[>] 0]
        (fun h : ℝ => Real.pi / Real.log (1 / h)) := by
  let t := fun h => 1/(-Stage7.Proofs.Tangents.slope q h)
  have hneg := (slope_limit q).eventually_lt_atBot 0
  have ht : Tendsto t (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,hneg.mono (fun h hn => (div_pos zero_lt_one (neg_pos.mpr hn)).ne')⟩
    simpa [t,one_div,Function.comp_def] using (tendsto_inv_atBot_zero.comp (slope_limit q)).neg
  have har : Tendsto (fun x : ℝ => Real.arctan x / x) (𝓝[≠] 0) (𝓝 1) := by
    have he : _root_.slope Real.arctan 0 = fun x => Real.arctan x / x := by
      funext x; simp [slope_def_field]
    simpa [he] using hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_arctan 0)
  have hr := (slope_ratio q).inv₀ (by positivity : 1/Real.pi ≠ 0)
  have hlim := (har.comp ht).mul (hr.div_const Real.pi)
  have hc : 1*((1/Real.pi)⁻¹/Real.pi)=1 := by field_simp
  rw [hc] at hlim
  apply (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr
  · apply hlim.congr'
    filter_upwards [Ioo_mem_nhdsGT (width_pos q),hneg,logScale_top.eventually_gt_atTop 0] with h hh hn hl
    have he := tangent_angle q σ hσ hh.1 hh.2 hn
    dsimp only [Function.comp_apply,Pi.div_apply]
    rw [he]
    change Real.arctan (t h)/t h * ((-(Stage7.Proofs.Tangents.slope q h)/logScale h)⁻¹/Real.pi) =
      Real.arctan (t h)/(Real.pi/logScale h)
    dsimp [t]; field_simp [hn.ne,hl.ne',Real.pi_ne_zero]
  · filter_upwards [logScale_top.eventually_gt_atTop 0] with h hh
    exact (div_pos Real.pi_pos hh).ne'

end ConstrainedGinibre.Stage9B.Proofs.Angle
end
