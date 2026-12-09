module

public import ConstrainedGinibre.Stage9
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage9B.Proofs.Slopes

/-! Stage 9B. Position. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre.Stage9B.Proofs.Position

open Stage7.Proofs.Geometry Stage7.Proofs.Tangents Slopes
open ConstrainedGinibre.Proofs.Coordinates (qRadius_pos)

def drop (q : QParam) (h : ℝ) := contactHeight q - H q h

def smoothPart (q : QParam) (h : ℝ) :=
  (2*Real.pi-Real.arccos q)*(arg q h+(q:ℝ))/(arcRoot q + arcRoot (arg q h)) +
    Real.log (qRadius q * numerator q (arg q h))

theorem smooth_diff (q : QParam) : DifferentiableAt ℝ (smoothPart q) 0 := by
  have he : arg q 0 = (q:ℝ) := by simp [arg]
  have hv := rad_pos q
  have ha : DifferentiableAt ℝ (arg q) 0 := by unfold arg; fun_prop
  have hx : DifferentiableAt ℝ (fun h => 1-(arg q h)^2) 0 := (differentiableAt_const (1:ℝ)).sub (ha.pow 2)
  have hr := hx.sqrt (by rw [he]; exact hv.ne')
  have hm := (hx.const_mul (1-(q:ℝ)^2)).sqrt (by rw [he]; exact (mul_pos hv hv).ne')
  have hn : DifferentiableAt ℝ (fun h => numerator q (arg q h)) 0 :=
    ((differentiableAt_const (1:ℝ)).sub (ha.const_mul (q:ℝ))).add hm
  unfold smoothPart
  apply DifferentiableAt.add
  · exact ((ha.add_const _).const_mul _).div (hr.const_add _) (by
      rw [he]; exact (add_pos (Real.sqrt_pos.mpr hv) (Real.sqrt_pos.mpr hv)).ne')
  · apply (hn.const_mul (qRadius q)).log
    rw [he]
    exact (mul_pos (qRadius_pos q) (num_pos q (abs_le.mpr (Ioo_subset_Icc_self q.property)))).ne'

theorem smooth_zero (q : QParam) : smoothPart q 0 =
    (2*Real.pi-Real.arccos q)*(q:ℝ)/arcRoot q + Real.log (2*qRadius q*(1-(q:ℝ)^2)) := by
  have hv : 0 < arcRoot q := Real.sqrt_pos.mpr (rad_pos q)
  have hn : numerator q q = 2*(1-(q:ℝ)^2) := by
    rw [numerator,Real.sqrt_mul_self (rad_pos q).le]; ring
  simp only [smoothPart,arg,zero_div,add_zero,hn]
  rw [show qRadius q*(2*(1-(q:ℝ)^2))=2*qRadius q*(1-(q:ℝ)^2) by ring]
  field_simp

theorem drop_eq (q : QParam) {h : ℝ} (hh : 0 < h) (hw : h < qRadius q*(1-(q:ℝ))) :
    drop q h = h/Real.pi*(logScale h+smoothPart q h) := by
  let u := arg q h
  have hR := qRadius_pos q
  have hd : u-(q:ℝ) = h/qRadius q := by dsimp [u,arg]; ring
  have huq : (q:ℝ) < u := sub_pos.mp (hd ▸ div_pos hh hR)
  have hu1 : u < 1 := by
    have := (div_lt_iff₀ hR).mpr (show h < (1-(q:ℝ))*qRadius q by rwa [mul_comm])
    dsimp [u,arg]; linarith
  have hui : u ∈ Ioo (-1:ℝ) 1 := ⟨q.property.1.trans huq,hu1⟩
  have hvq := rad_pos q
  have hvu : 0 < 1-u^2 := rad_pos (⟨u,hui⟩ : QParam)
  have hs : 0 < arcRoot q + arcRoot u := add_pos (Real.sqrt_pos.mpr hvq) (Real.sqrt_pos.mpr hvu)
  have hv : (arcRoot q - arcRoot u) * (arcRoot q + arcRoot u) = (u-(q:ℝ))*(u+(q:ℝ)) := by
    dsimp [arcRoot]; nlinarith only [Real.sq_sqrt hvq.le,Real.sq_sqrt hvu.le]
  have hr : arcRoot q - arcRoot u = h/qRadius q*(u+(q:ℝ))/(arcRoot q+arcRoot u) :=
    (eq_div_iff hs.ne').mpr (hd ▸ hv)
  have hn := num_pos q (abs_le.mpr (Ioo_subset_Icc_self hui))
  have hy : H q h = qRadius q/Real.pi*((2*Real.pi-Real.arccos q)*arcRoot u -
      (u-(q:ℝ))*Real.log (numerator q u/|u-(q:ℝ)|)) := by
    change hardHeight q u = _
    rw [hardHeight,IccExtend_of_mem _ _ (Ioo_subset_Icc_self hui)]
    simp only [height,ite_eq_right huq.ne']; rfl
  rw [drop,hy,contactHeight,smoothPart,logScale]
  change _ = h/Real.pi*(Real.log (1/h)+((2*Real.pi-Real.arccos q)*(u+(q:ℝ))/(arcRoot q+arcRoot u)+Real.log (qRadius q*numerator q u)))
  rw [abs_of_pos (sub_pos.mpr huq),hd,Real.log_div hn.ne' (div_pos hh hR).ne',
    Real.log_div hh.ne' hR.ne',Real.log_mul hR.ne' hn.ne',one_div,Real.log_inv]
  change qRadius q/Real.pi*(2*Real.pi-Real.arccos q)*arcRoot q - _ = _
  calc
    _ = qRadius q/Real.pi*(2*Real.pi-Real.arccos q)*(arcRoot q-arcRoot u) +
        h/Real.pi*(Real.log (numerator q u)-(Real.log h-Real.log (qRadius q))) := by
          field_simp [hR.ne',Real.pi_ne_zero]; ring
    _ = _ := by rw [hr]; field_simp [hR.ne',Real.pi_ne_zero,hs.ne']; ring

theorem contact_position_expansion (q : QParam) :
    let R := qRadius q
    let α := Real.arccos (q : ℝ)
    let s := fun h : ℝ => contactHeight q - (freeBoundaryArc q 1 h).im
    ((fun h : ℝ => s h - h / Real.pi *
        (Real.log (2 * R * (1 - (q : ℝ)^2) / h) +
         (2 * Real.pi - α) * (q : ℝ) / Real.sqrt (1 - (q : ℝ)^2)))
      =O[𝓝[>] 0] (fun h : ℝ => h^2)) ∧
    ((fun h : ℝ => s h - h / Real.pi * Real.log (1 / h))
      =O[𝓝[>] 0] (fun h : ℝ => h)) := by
  dsimp only
  have hd := (smooth_diff q).isBigO_sub.mono (nhdsWithin_le_nhds (s := Ioi 0))
  have hi := Asymptotics.isBigO_refl (fun h : ℝ => h) (𝓝[>] 0)
  have hc := ((smooth_diff q).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).isBigO_one ℝ
  have hex : ∀ h : ℝ, contactHeight q - (freeBoundaryArc q 1 h).im = drop q h := by
    intro h; simp [drop,freeBoundaryArc,H]
  simp_rw [hex]
  constructor
  · apply ((hi.mul hd).const_mul_left (1/Real.pi)).congr'
    · filter_upwards [Ioo_mem_nhdsGT (width_pos q)] with h hh
      rw [drop_eq q hh.1 hh.2,smooth_zero,Real.log_div (by exact (mul_pos (mul_pos (by norm_num) (qRadius_pos q)) (rad_pos q)).ne') hh.1.ne']
      simp only [logScale,one_div,Real.log_inv,sub_zero,arcRoot]
      ring
    · exact .of_forall fun h => by dsimp; ring
  · apply ((hi.mul hc).const_mul_left (1/Real.pi)).congr'
    · filter_upwards [Ioo_mem_nhdsGT (width_pos q)] with h hh
      rw [drop_eq q hh.1 hh.2]; unfold logScale; ring
    · exact .of_forall fun h => by simp

end ConstrainedGinibre.Stage9B.Proofs.Position
end
