module

public import ConstrainedGinibre.Stage3.Definitions
public import ConstrainedGinibre.Stage3.Proofs.Orientation
public import ConstrainedGinibre.Stage3.Proofs.Trace
public import Mathlib.Tactic

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage3.Proofs.Slopes

open Orientation Trace
open Stage2.Proofs

def realLift (σ : ℝ) (hσ : |σ|=1) (s : ℝ) : closedExterior :=
  ⟨((σ*max s 1:ℝ):ℂ), by
    change 1 ≤ ‖((σ*max s 1:ℝ):ℂ)‖
    simp [abs_mul, hσ, abs_of_nonneg (zero_le_one.trans (le_max_right s 1))]⟩

theorem endpoint_slope (p : MixedWall) (σ : ℝ) (hσ : |σ| = 1) {s : ℝ} (hs : 1 ≤ s) :
    σ*(closedExteriorMap p (realLift σ hσ 1)).re + p.radius*(s-1) ≤
      σ*(closedExteriorMap p (realLift σ hσ s)).re := by
  let G := fun y => σ*(closedExteriorMap p (realLift σ hσ y)).re-p.radius*y
  have hcont : Continuous G := by
    have hl : Continuous (realLift σ hσ) := by apply Continuous.subtype_mk; change Continuous (fun y : ℝ => ((σ*max y 1 : ℝ):ℂ)); fun_prop
    exact (continuous_const.mul (Complex.continuous_re.comp ((schwarz_extension p).2.1.comp hl))).sub (continuous_const.mul continuous_id)
  have hd (y : ℝ) (hy : 1 < y) : ∃ d ≥ (0:ℝ), HasDerivAt G d y := by
    have hsy : 1 < |σ*y| := by simpa [abs_mul,hσ,abs_of_pos (by linarith : 0<y)] using hy
    obtain ⟨d,hd,hR⟩ := exteriorMap_real_deriv_ge p hsy
    change HasDerivAt (planeMap p) (d : ℂ) ((σ*y:ℝ):ℂ) at hd
    have hreal : HasDerivAt (fun x : ℝ => (planeMap p (x:ℂ)).re) d (σ*y) := hd.real_of_complex
    have hh := ((hreal.comp y ((hasDerivAt_id y).const_mul σ)).const_mul σ).sub ((hasDerivAt_id y).const_mul p.radius)
    have hsq : σ*σ = 1 := by nlinarith [sq_abs σ]
    refine ⟨_, ?_, hh.congr_of_eventuallyEq ?_⟩
    · nlinarith [congrArg (fun x : ℝ => x*d) hsq]
    · filter_upwards [lt_mem_nhds hy] with v hv
      have hn : 1 < ‖((σ*v:ℝ):ℂ)‖ := by simpa [abs_mul,hσ,abs_of_pos (by linarith : 0<v)] using hv
      let w : openExterior := ⟨((σ*v:ℝ):ℂ),hn⟩
      have he : realLift σ hσ v = incl w := by apply Subtype.ext; simp [realLift,incl,w,max_eq_left hv.le]
      change σ*(closedExteriorMap p (realLift σ hσ v)).re - p.radius*v = σ*(planeMap p ((σ*v:ℝ):ℂ)).re-p.radius*v
      rw [he, show closedExteriorMap p (incl w) = exteriorMap p w from ((schwarz_extension p).2.2 w).2]
      rfl
  have HM : MonotoneOn G (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) hcont.continuousOn
    · intro y hy
      obtain ⟨_,_,h⟩ := hd y (by simpa using hy)
      exact h.differentiableAt.differentiableWithinAt
    · intro y hy
      obtain ⟨_,hn,h⟩ := hd y (by simpa using hy)
      rwa [h.deriv]
  have H := HM (show (1:ℝ) ∈ Ici 1 from le_rfl) hs hs
  dsimp [G] at H
  linarith

theorem real_bounds (p : MixedWall) {s : ℝ} (hs : 1 < |s|) :
    (1 < s → boundaryX p 0 + p.radius*(s-1) ≤ (planeMap p (s:ℂ)).re) ∧
    (s < -1 → (planeMap p (s:ℂ)).re ≤ boundaryX p Real.pi + p.radius*(s+1)) := by
  have hn : 1 < ‖(s:ℂ)‖ := by simpa using hs
  let w : openExterior := ⟨(s:ℂ),hn⟩
  have hmap : closedExteriorMap p (incl w) = planeMap p (s:ℂ) := ((schwarz_extension p).2.2 w).2
  constructor
  · intro h
    have A := endpoint_slope p 1 (by norm_num) h.le
    have he : realLift 1 (by norm_num) 1 = unitExteriorPoint 0 := by apply Subtype.ext; simp [realLift,unitExteriorPoint,circleMap]
    have hw : realLift 1 (by norm_num) s = incl w := by apply Subtype.ext; simp [realLift,incl,w,max_eq_left h.le]
    rw [he,hw,exteriorMap_trace,hmap] at A
    simpa [boundaryPoint] using A
  · intro h
    have A := endpoint_slope p (-1) (by norm_num) (s := -s) (by linarith)
    have he : realLift (-1) (by norm_num) 1 = unitExteriorPoint Real.pi := by apply Subtype.ext; simp [realLift,unitExteriorPoint,circleMap]
    have hw : realLift (-1) (by norm_num) (-s) = incl w := by apply Subtype.ext; simp [realLift,incl,w,max_eq_left (by linarith : 1 ≤ -s)]
    rw [he,hw,exteriorMap_trace,hmap] at A
    change -1 * boundaryX p Real.pi + _ ≤ _ at A
    linarith

theorem wallG_slope (p : MixedWall) {x y : ℝ} (h : x ≤ y) :
    2*(y-x) ≤ wallG p y-wallG p x := by
  have hm := min_le_min_right (0:ℝ) (sub_le_sub_right h (p.wall:ℝ))
  unfold wallG
  linarith only [mul_le_mul_of_nonneg_left hm p.time.property]


end ConstrainedGinibre.Stage3.Proofs.Slopes
end
