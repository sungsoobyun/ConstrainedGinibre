module

public import ConstrainedGinibre.Stage9.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage9.Proofs.RateJet

/-! Stage 9. GapJet. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre.Stage9.Proofs.GapJet

open RateChart RateFunctions RateJet
abbrev b := Real.sqrt 2
def L₁ (h : ℝ) := F₁ (-1+h)
def L₂ (h : ℝ) := F₂ (-1+h)
def L₃ (h : ℝ) := F₃ (-1+h)
def U₁ (h : ℝ) := -2*(b-h)+F₁ (b-h)
def U₂ (h : ℝ) := 2-F₂ (b-h)
def U₃ (h : ℝ) := F₃ (b-h)

theorem shift {f : ℝ → ℝ} {g c h : ℝ} (hf : HasDerivAt f g (c+h)) : HasDerivAt (fun h => f (c+h)) g h := by
  apply (hf.comp h ((hasDerivAt_id h).const_add c)).congr_deriv;ring
theorem reflect {f : ℝ → ℝ} {g c h : ℝ} (hf : HasDerivAt f g (c-h)) : HasDerivAt (fun h => f (c-h)) (-g) h := by
  apply (hf.comp h ((hasDerivAt_const h c).sub (hasDerivAt_id h))).congr_deriv;ring
theorem dL₁ (h : ℝ) : HasDerivAt leftRateGap (L₁ h) h := shift (d₁ _)
theorem dL₂ (h : ℝ) : HasDerivAt L₁ (L₂ h) h := shift (d₂ _)
theorem dL₃ (h : ℝ) : HasDerivAt L₂ (L₃ h) h := shift (d₃ _)
theorem dU₁ (h : ℝ) : HasDerivAt rightRateGap (U₁ h) h := by
  have hq := ((((hasDerivAt_const h b).sub (hasDerivAt_id h)).pow 2).add_const (Real.log 2/2)).sub (reflect (d₁ (b-h)))
  apply hq.congr_deriv;unfold U₁;simp <;> ring
theorem dU₂ (h : ℝ) : HasDerivAt U₁ (U₂ h) h := by
  apply ((((hasDerivAt_const h b).sub (hasDerivAt_id h)).const_mul (-2)).add (reflect (d₂ (b-h)))).congr_deriv
  unfold U₂;ring
theorem dU₃ (h : ℝ) : HasDerivAt U₂ (U₃ h) h := by
  apply ((hasDerivAt_const h (2:ℝ)).sub (reflect (d₃ (b-h)))).congr_deriv
  unfold U₃;ring
theorem WL : W (-1) = -1 := (left_branch le_rfl).1
theorem WR : W 1=b := by simpa [b] using (right_branch (x:=1) le_rfl).1
theorem RL : R (-1)=1 := by simp [R,D_left le_rfl]
theorem RR : R 1=1/b := by simp [R,D_right le_rfl,b]
theorem initialL : leftRateGap 0=0 ∧ L₁ 0=0 ∧ L₂ 0=0 := by
  have hi : I (-1) = -1 := by simpa only [WL] using inv_W (-1)
  have hrate : fullRate (-1)=0 := by rw [←WL,full_chart];exact (left_branch le_rfl).2.2
  simp [leftRateGap,L₁,L₂,F₁,F₂,hi,hrate,RL,(left_branch (x:=-1) le_rfl).2.1]
theorem initialU : rightRateGap 0=0 ∧ U₁ 0=0 ∧ U₂ 0=0 := by
  have hi : I b=1 := WR ▸ inv_W 1
  obtain ⟨-,hm,he⟩ := right_branch (x:=1) le_rfl
  have hrate : fullRate b=b^2+Real.log 2/2 := by rw [← WR,full_chart,he,WR];simp [b]
  have hb : b^2=2 := Real.sq_sqrt (by norm_num)
  simp only [rightRateGap,sub_zero,hrate,sub_self,U₁,F₁,hi,hm,mul_one,U₂,F₂,RR,div_pow,one_pow,hb]
  norm_num [b] <;> ring
theorem iterL : iteratedDeriv 1 leftRateGap=L₁ ∧ iteratedDeriv 2 leftRateGap=L₂ ∧ iteratedDeriv 3 leftRateGap=L₃ := by
  have h1 := funext fun h => (dL₁ h).deriv
  have h2 := funext fun h => (dL₂ h).deriv
  have h3 := funext fun h => (dL₃ h).deriv
  simp only [show 3=2+1 by rfl,show 2=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero,h1,h2,h3,and_self]
theorem iterU : iteratedDeriv 1 rightRateGap=U₁ ∧ iteratedDeriv 2 rightRateGap=U₂ ∧ iteratedDeriv 3 rightRateGap=U₃ := by
  have h1 := funext fun h => (dU₁ h).deriv
  have h2 := funext fun h => (dU₂ h).deriv
  have h3 := funext fun h => (dU₃ h).deriv
  simp only [show 3=2+1 by rfl,show 2=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero,h1,h2,h3,and_self]

end ConstrainedGinibre.Stage9.Proofs.GapJet
end
