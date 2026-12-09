module

public import ConstrainedGinibre.Stage9
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage7.Proofs.Tangents

/-! Stage 9B. Slopes. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre.Stage9B.Proofs.Slopes

open Stage7.Proofs.Geometry Stage7.Proofs.Tangents
open ConstrainedGinibre.Proofs.Coordinates (qRadius_pos)

def logScale (h : ℝ) := Real.log (1/h)

theorem logScale_top : Tendsto logScale (𝓝[>] 0) atTop := by
  change Tendsto (fun h : ℝ => Real.log (1/h)) _ _
  simp only [one_div]
  exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

def boundedSlope (q : QParam) (h : ℝ) := (regular q (arg q h) - Real.log (qRadius q))/Real.pi

theorem bounded_limit (q : QParam) : Tendsto (boundedSlope q) (𝓝[>] 0) (𝓝 (boundedSlope q 0)) := by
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
  unfold boundedSlope
  simpa only [hz,Function.comp_apply] using! ((hfin.sub_const (Real.log (qRadius q))).div_const Real.pi)

theorem slope_split (q : QParam) {h : ℝ} (hh : 0 < h) :
    slope q h = boundedSlope q h - logScale h/Real.pi := by
  simp only [Stage7.Proofs.Tangents.slope,boundedSlope,logScale,one_div,Real.log_inv,Real.log_div hh.ne' (qRadius_pos q).ne']
  ring

theorem derivatives (q : QParam) {h : ℝ} (hh : 0 < h) (hw : h < qRadius q*(1-(q:ℝ))) :
    HasDerivAt (H q) (slope q h) h ∧
    deriv (hardHeight q) ((q:ℝ)+h/qRadius q)/qRadius q = slope q h := by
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
    dsimp [Stage7.Proofs.Tangents.slope,regular,arcRoot,numerator]
    field_simp [hR.ne', Real.pi_ne_zero]
    ring
  refine ⟨hh',?_⟩
  have he := (hglob.comp h ha).deriv
  change deriv (H q) h = _ at he
  have he' := hh'.deriv
  rw [he] at he'
  rw [show (q:ℝ)+h/qRadius q = arg q h from rfl,hglob.deriv]
  simpa only [mul_one_div] using he'

theorem slope_ratio (q : QParam) :
    Tendsto (fun h => -(slope q h)/logScale h) (𝓝[>] 0) (𝓝 (1/Real.pi)) := by
  have hc := (bounded_limit q).div_atTop logScale_top
  have hlim := (tendsto_const_nhds (x := 1/Real.pi)).sub hc
  rw [sub_zero] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin,logScale_top.eventually_gt_atTop 0] with h hh hp
  rw [slope_split q hh]
  field_simp [hp.ne',Real.pi_ne_zero] <;> ring

theorem contact_slope_expansion (q : QParam) :
    (fun h : ℝ => deriv (hardHeight q) ((q : ℝ) + h / qRadius q) / qRadius q +
      Real.log (1 / h) / Real.pi) =O[𝓝[>] 0] (fun _ : ℝ => (1 : ℝ)) := by
  apply ((bounded_limit q).isBigO_one ℝ).congr' _ (EventuallyEq.rfl)
  filter_upwards [Ioo_mem_nhdsGT (width_pos q)] with h hh
  rw [(derivatives q hh.1 hh.2).2, slope_split q hh.1]
  unfold logScale
  ring

end ConstrainedGinibre.Stage9B.Proofs.Slopes
end
