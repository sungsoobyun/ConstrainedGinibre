module

public import ConstrainedGinibre.Stage7.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage7.Proofs.Geometry
public import Mathlib.Analysis.Complex.RealDeriv

/-! Stage 7. Tangents. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre.Stage7.Proofs.Tangents

open ConstrainedGinibre.Proofs.Coordinates (qRadius_pos)
open Geometry

def arg (q : QParam) (h : ℝ) := (q:ℝ) + h / qRadius q
def arcRoot (x : ℝ) := Real.sqrt (1-x^2)
def numerator (q : QParam) (x : ℝ) := 1-(q:ℝ)*x+Real.sqrt ((1-(q:ℝ)^2)*(1-x^2))
def regular (q : QParam) (x : ℝ) :=
  (arcRoot q - (2*Real.pi-Real.arccos q)*x)/arcRoot x - Real.log (numerator q x)
def slope (q : QParam) (h : ℝ) := (1/Real.pi)*(regular q (arg q h) + Real.log (h/qRadius q))

theorem rad_pos (q : QParam) : 0 < 1-(q:ℝ)^2 := by
  nlinarith [mul_pos (sub_pos.mpr q.property.2) (show 0 < (q:ℝ)+1 by linarith [q.property.1])]

theorem num_pos (q : QParam) {x : ℝ} (hx : |x| ≤ 1) : 0 < numerator q x := by
  have h : (q:ℝ)*x < 1 := calc
    _ ≤ |(q:ℝ)*x| := le_abs_self _
    _ = |(q:ℝ)| * |x| := abs_mul _ _
    _ ≤ |(q:ℝ)| * 1 := mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    _ < 1 := by simpa using abs_lt.mpr q.property
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr h) (Real.sqrt_nonneg _)

theorem slope_limit (q : QParam) : Tendsto (slope q) (𝓝[>] 0) atBot := by
  have ha : Continuous (arg q) := continuous_const.add (continuous_id.div_const _)
  have har : arcRoot q ≠ 0 := (Real.sqrt_pos.mpr (rad_pos q)).ne'
  have hm : numerator q q ≠ 0 := (num_pos q (abs_le.mpr (Ioo_subset_Icc_self q.property))).ne'
  have hreg : ContinuousAt (regular q) (q:ℝ) := by
    unfold regular
    apply ContinuousAt.sub
    · exact (by fun_prop : ContinuousAt (fun x : ℝ => arcRoot q - (2*Real.pi - Real.arccos q)*x) (q:ℝ)).div
        (by unfold arcRoot; fun_prop) har
    · exact (by unfold numerator; fun_prop : ContinuousAt (numerator q) (q:ℝ)).log hm
  have hz : arg q 0 = (q:ℝ) := by simp [arg]
  have hfin := hreg.tendsto.comp (hz ▸ (ha.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  have hsmall : Tendsto (fun h : ℝ => h/qRadius q) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, by filter_upwards [self_mem_nhdsWithin] with h hh; exact div_pos hh (qRadius_pos q)⟩
    simpa using ((continuous_id.div_const (qRadius q)).continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  exact ((Real.tendsto_log_nhdsGT_zero.comp hsmall).atBot_add hfin).const_mul_atBot (by positivity : 0 < 1/Real.pi) |>.congr
    (fun h => by dsimp [slope,Function.comp_def]; ring)

theorem arc_derivative (q : QParam) (s : ℝ) {h : ℝ} (hh : 0 < h) (hw : h < qRadius q*(1-(q:ℝ))) :
    HasDerivAt (freeBoundaryArc q s) (Complex.mk 1 (s * slope q h)) h := by
  have hR := qRadius_pos q
  have hp : 0 < h/qRadius q := div_pos hh hR
  have hu : arg q h ∈ Ioo (-1:ℝ) 1 := by
    dsimp [arg]
    constructor
    · linarith [q.property.1]
    · have : h/qRadius q < 1-(q:ℝ) := (div_lt_iff₀ hR).mpr (by linarith only [hw, mul_comm (qRadius q) (1-(q:ℝ))])
      linarith
  have hn : arg q h ≠ (q:ℝ) := by dsimp [arg]; linarith
  have hglob := height_hasDerivAt q hu hn
  change HasDerivAt (hardHeight q) _ _ at hglob
  have ha : HasDerivAt (arg q) (1/qRadius q) h := ((hasDerivAt_id h).div_const _).const_add _
  have hh' : HasDerivAt (H q) (slope q h) h := by
    apply (hglob.comp h ha).congr_deriv
    have hd : |arg q h - (q:ℝ)| = h/qRadius q := by simp [arg,abs_of_pos hp]
    have hlog := Real.log_div (num_pos q (abs_le.mpr (Ioo_subset_Icc_self hu))).ne' hp.ne'
    unfold numerator at hlog
    rw [hd,hlog]
    dsimp [slope,regular,arcRoot,numerator]
    field_simp [hR.ne', Real.pi_ne_zero]
    ring
  have hd := ((hasDerivAt_id h).const_add (qWall q)).ofReal_comp.add (((hh'.const_mul s).ofReal_comp).mul_const Complex.I)
  change HasDerivAt (fun y => Complex.mk (qWall q + y) (s * H q y)) _ h
  have hfun : (fun y : ℝ => Complex.mk (qWall q + y) (s * H q y)) =
      ((fun y : ℝ => ((qWall q + y : ℝ) : ℂ)) + fun y : ℝ => ((s * H q y : ℝ) : ℂ) * Complex.I) := by
    funext y
    exact Complex.mk_eq_add_mul_I _ _
  rw [hfun, Complex.mk_eq_add_mul_I, Complex.ofReal_one]
  exact hd

theorem freeBoundary_tangential_contact (q : QParam) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let γ := freeBoundaryArc q s
    let v := (-s) • Complex.I
    γ 0 = Complex.mk (qWall q) (s * contactHeight q) ∧
      (∀ᶠ h : ℝ in 𝓝[>] 0, γ h ∈ frontier (hardBulk q) ∧
        γ 0 + h • v ∈ frontier (hardBulk q) ∧ DifferentiableAt ℝ γ h ∧ deriv γ h ≠ 0) ∧
      Tendsto (fun h : ℝ => ‖deriv γ h‖⁻¹ • deriv γ h) (𝓝[>] 0) (𝓝 v) ∧
      Tendsto (fun h : ℝ => InnerProductGeometry.angle (deriv γ h) v) (𝓝[>] 0) (𝓝 0) := by
  dsimp only
  let v : ℂ := (-s) • Complex.I
  have hv : ‖v‖ = 1 := by rcases hs with rfl|rfl <;> simp [v]
  have hv₀ : v ≠ 0 := fun hz => by simp [hz] at hv
  have hdr : ∀ᶠ h in 𝓝[>] (0:ℝ), HasDerivAt (freeBoundaryArc q s) (Complex.mk 1 (s * slope q h)) h := by
    filter_upwards [Ioo_mem_nhdsGT (width_pos q)] with h hh
    exact arc_derivative q s hh.1 hh.2
  have hD := slope_limit q
  let c (h : ℝ) := -(slope q h)⁻¹
  have hc : Tendsto c (𝓝[>] 0) (𝓝 0) := by simpa [c,Function.comp_def] using (tendsto_inv_atBot_zero.comp hD).neg
  have hneg := hD.eventually_lt_atBot 0
  have hscaled : Tendsto (fun h => c h • deriv (freeBoundaryArc q s) h) (𝓝[>] 0) (𝓝 v) := by
    have hf : Continuous (fun x : ℝ => Complex.mk x (-s)) := Stage4.Proofs.Fubini.continuous_mk continuous_id continuous_const
    have hz : Complex.mk 0 (-s) = v := by apply Complex.ext <;> simp [v,Complex.real_smul]
    rw [← hz]
    apply (hf.continuousAt.tendsto.comp hc).congr'
    filter_upwards [hdr,hneg] with h hd hh
    rw [hd.deriv]
    apply Complex.ext <;> simp [Complex.real_smul,c]
    field_simp [hh.ne]
  have hcpos : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < c h := hneg.mono fun h hh => neg_pos.mpr (inv_lt_zero.mpr hh)
  have hu : Tendsto (fun h => ‖deriv (freeBoundaryArc q s) h‖⁻¹ • deriv (freeBoundaryArc q s) h) (𝓝[>] 0) (𝓝 v) := by
    have hh := (hscaled.norm.inv₀ (norm_ne_zero_iff.mpr hv₀)).smul hscaled
    rw [hv,inv_one,one_smul] at hh
    apply hh.congr'
    filter_upwards [hcpos] with h hp
    exact NormedSpace.normalize_smul_of_pos hp _
  have ha := (InnerProductGeometry.continuousAt_angle (x := (v,v)) hv₀ hv₀).tendsto.comp (hscaled.prodMk_nhds tendsto_const_nhds)
  rw [InnerProductGeometry.angle_self hv₀] at ha
  refine ⟨?_, ?_, hu, ha.congr' ?_⟩
  · change Complex.mk (qWall q+0) (s*H q 0) = _
    rw [H_zero,add_zero]
  · filter_upwards [adjacent q hs,hdr] with h hG hd
    refine ⟨hG.1,hG.2,hd.differentiableAt,?_⟩
    rw [hd.deriv]
    intro hz
    have := congrArg Complex.re hz
    norm_num at this
  · filter_upwards [hcpos] with h hp
    exact InnerProductGeometry.angle_smul_left_of_pos _ _ hp

end ConstrainedGinibre.Stage7.Proofs.Tangents
end
