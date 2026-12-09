module

public import ConstrainedGinibre.Stage2.Definitions
public import ConstrainedGinibre.Stage2.Proofs.Expansion
public import ConstrainedGinibre.Stage2.Frozen.CosineCoeffDecay
public import Mathlib.Tactic

/-! Proofs for the Growth results of Stage 2. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre.Stage2.Proofs.Growth

local notation "unitAt" => circleMap (0 : ℂ) 1
local notation "kernelAt" => fun (w : ℂ) (v : ℝ) => (w + unitAt v) / (w - unitAt v)
local notation "Hform" => fun (p : MixedWall) (w : ℂ) =>
  (1 / (2 * (Real.pi : ℂ))) * ∫ v in -Real.pi..Real.pi,
    kernelAt w v * (boundaryX p v : ℂ)
local notation "Fform" => fun (p : MixedWall) (w : ℂ) =>
  (p.radius : ℂ) * (w - w⁻¹) + Hform p w
local notation "modeAt" => fun (α : OpenAngle) (n : ℕ) (w : ℂ) =>
  (cosineCoeff α (n+1) : ℂ) / w ^ (n+1)

theorem bound (p : MixedWall) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : openExterior, ‖exteriorMap p w - (p.radius:ℂ)*(w:ℂ)‖ ≤ C := by
  let A := ((1-p.strength)*p.radius:ℝ)
  let B := p.strength*p.radius
  let D := ∑' n : ℕ, |cosineCoeff p.angle (n+1)|
  refine ⟨|p.radius| + |p.constantTerm| + |A| + |B| * D,by dsimp [D]; positivity,?_⟩
  intro w
  have hw : 1 ≤ ‖(w:ℂ)‖ := (show 1 < ‖(w:ℂ)‖ from w.property).le
  have hs := (cosineCoeff_decay p.angle).2
  have hm (n : ℕ) : ‖modeAt p.angle n (w:ℂ)‖ ≤ |cosineCoeff p.angle (n+1)| := by
    simp only [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact div_le_self (abs_nonneg _) (one_le_pow₀ hw)
  have hS := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hm hs
  have hD : ‖∑' n : ℕ, modeAt p.angle n w‖ ≤ D :=
    (norm_tsum_le_tsum_norm hS).trans (Summable.tsum_le_tsum hm hS hs)
  let t := ∑' n : ℕ, modeAt p.angle n (w:ℂ)
  have he : exteriorMap p w - (p.radius:ℂ)*(w:ℂ) =
      -((p.radius:ℂ)/(w:ℂ)) + (p.constantTerm:ℂ) + (A:ℂ)/(w:ℂ) + (B:ℂ)*t := by
    rw [exteriorMap,Expansion.schwarz_series]
    dsimp only [A,B,t]
    ring
  rw [he]
  have hs₁ := norm_add_le (-((p.radius:ℂ)/(w:ℂ))) (p.constantTerm:ℂ)
  have hs₂ := norm_add_le (-((p.radius:ℂ)/(w:ℂ)) + (p.constantTerm:ℂ)) ((A:ℂ)/(w:ℂ))
  have hs₃ := norm_add_le (-((p.radius:ℂ)/(w:ℂ)) + (p.constantTerm:ℂ) + (A:ℂ)/(w:ℂ)) ((B:ℂ)*t)
  simp only [norm_neg,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs] at hs₁ hs₂ hs₃
  linarith only [hs₁,hs₂,hs₃,div_le_self (abs_nonneg p.radius) hw,div_le_self (abs_nonneg A) hw,
    mul_le_mul_of_nonneg_left hD (abs_nonneg B)]

theorem ratio (p : MixedWall) :
    Tendsto (fun w : ℂ => Fform p w / w) (cocompact ℂ) (𝓝 (p.radius:ℂ)) := by
  obtain ⟨C,hC,hbound⟩ := bound p
  have hne := tendsto_norm_cocompact_atTop (E := ℂ) (Ioi_mem_atTop (1:ℝ))
  have hi : Tendsto (fun w : ℂ => ‖w‖⁻¹) (cocompact ℂ) (𝓝 0) := tendsto_norm_cocompact_atTop.inv_tendsto_atTop
  have hlim : Tendsto (fun w : ℂ => C / ‖w‖) (cocompact ℂ) (𝓝 0) := by
    simpa [div_eq_mul_inv] using hi.const_mul C
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [hne] with w hw
  have hz : w ≠ 0 := by intro h; change 1 < ‖w‖ at hw; norm_num [h] at hw
  rw [show Fform p w / w - (p.radius:ℂ) = (Fform p w - (p.radius:ℂ)*w)/w by field_simp,norm_div]
  exact div_le_div_of_nonneg_right (hbound ⟨w,hw⟩) (norm_nonneg _)

theorem large (p : MixedWall) (z : ℂ) : ∃ w : openExterior, exteriorMap p w ≠ z := by
  obtain ⟨C,_,hC⟩ := bound p
  have hp : 0 < p.radius := angularRadius_pos _ _
  let t := max 1 ((C+‖z‖)/p.radius)+1
  have ht : 1 < t := (le_max_left ..).trans_lt (lt_add_one _)
  have ht' : (C+‖z‖)/p.radius < t := (le_max_right ..).trans_lt (lt_add_one _)
  let w : openExterior := ⟨(t:ℂ),by change 1 < ‖(t:ℂ)‖; simpa [abs_of_pos (by linarith : 0<t)] using ht⟩
  refine ⟨w, ?_⟩
  intro h
  have H := norm_sub_le (exteriorMap p w) (exteriorMap p w-(p.radius:ℂ)*(w:ℂ))
  rw [sub_sub_cancel, norm_mul] at H
  have hW : ‖(w:ℂ)‖ = t := by simp [w,abs_of_pos (by linarith : 0<t)]
  rw [hW,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at H
  have hh := hC w
  rw [h] at H hh
  have hh' := (div_lt_iff₀ hp).mp ht'
  linarith

end ConstrainedGinibre.Stage2.Proofs.Growth
end
