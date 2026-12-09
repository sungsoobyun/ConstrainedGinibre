module

public import ConstrainedGinibre.Stage6.Definitions
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! Stage 6. StirlingLimit. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre.Stage6.Proofs.StirlingLimit

open scoped Asymptotics

def logZ (n : ℕ) : ℝ := (∑ j ∈ Finset.range n, Real.log (((j+1).factorial : ℕ) : ℝ)) -
  (n : ℝ) * (n+1) / 2 * Real.log n

theorem increment (n : ℕ) : logZ (n+1) - logZ n =
    Real.log (((n+1).factorial : ℕ) : ℝ) - ((n:ℝ)+1) * Real.log ((n:ℝ)+1) -
    (n:ℝ)*((n:ℝ)+1)/2 * (Real.log ((n:ℝ)+1) - Real.log n) := by
  simp only [logZ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
  ring

theorem factorial_error :
    Tendsto (fun n : ℕ => (Real.log (n.factorial : ℝ) - (n:ℝ) * Real.log n) / n) atTop (𝓝 (-1)) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs := (Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)).div_atTop hn
  have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hn
  have hc : Tendsto (fun n : ℕ => Real.log 2 / (n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hn
  have ht := (hs.add ((hc.add hl).const_mul (1/2:ℝ))).sub (tendsto_const_nhds (x := (1:ℝ)))
  norm_num at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with n h
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have he := Stirling.log_stirlingSeq_formula n
  rw [Real.log_div hn' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by norm_num) hn'] at he
  dsimp [Function.comp_def, id] at *
  rw [he]
  field_simp
  ring

theorem log_increment :
    Tendsto (fun n : ℕ => (n:ℝ)*(Real.log ((n:ℝ)+1)-Real.log n)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
  have hl : Tendsto (fun n : ℕ => 1-1/((n:ℝ)+1)) atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub hinv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  all_goals filter_upwards [eventually_ge_atTop 1] with n hn
  all_goals have h : 0 < (n:ℝ) := by exact_mod_cast hn
  all_goals have hp : 0 < (n:ℝ)+1 := by positivity
  all_goals rw [← Real.log_div hp.ne' h.ne']
  · have ht := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (div_pos hp h)) h.le
    apply le_trans _ ht
    rw [inv_div]
    apply le_of_eq
    field_simp
    ring
  · have ht := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp h)) h.le
    apply le_trans ht
    apply le_of_eq
    field_simp
    ring

theorem increment_limit :
    Tendsto (fun n : ℕ => (logZ (n+1)-logZ n) / (2*(n:ℝ)+1)) atTop (𝓝 (-(3/4:ℝ))) := by
  have hf := factorial_error.comp (tendsto_add_atTop_nat 1)
  have hi : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
  have ht := (hf.sub (log_increment.div_const 2)).div
    ((tendsto_const_nhds (x := (2:ℝ))).sub hi) (by norm_num)
  norm_num at ht
  apply ht.congr'
  apply Eventually.of_forall
  intro n
  dsimp
  rw [increment]
  try push_cast
  have h₁ : (n:ℝ)+1 ≠ 0 := by positivity
  have h₂ : 2*(n:ℝ)+1 ≠ 0 := by positivity
  rw [show 2 - ((n:ℝ)+1)⁻¹ = (2*(n:ℝ)+1)/((n:ℝ)+1) by field_simp; ring]
  field_simp [h₁, h₂] <;> ring

theorem sum_odd (n : ℕ) : (∑ j ∈ Finset.range n, (2*(j:ℝ)+1)) = (n:ℝ)^2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem logZ_limit : Tendsto (fun n : ℕ => logZ n / (n:ℝ)^2) atTop (𝓝 (-(3/4:ℝ))) := by
  let f (n : ℕ) := logZ (n+1) - logZ n + (3/4:ℝ)*(2*(n:ℝ)+1)
  let g (n : ℕ) := 2*(n:ℝ)+1
  have hfg : f =o[atTop] g := by
    apply Asymptotics.isLittleO_of_tendsto (fun n h => (ne_of_gt (show 0 < g n by dsimp [g]; positivity) h).elim)
    have ht := increment_limit.add (tendsto_const_nhds (x := (3/4:ℝ)))
    norm_num at ht
    apply ht.congr fun n => by dsimp [f,g]; field_simp <;> ring
  have ht := hfg.sum_range (show 0 ≤ g from fun n => by dsimp [g]; positivity) (by
    simpa only [g,sum_odd,Function.comp_def] using ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  have he (n : ℕ) : (∑ j ∈ Finset.range n, f j) = logZ n + (3/4:ℝ)*(n:ℝ)^2 := by
    induction n with
    | zero => simp [logZ]
    | succ n ih => rw [Finset.sum_range_succ, ih]; dsimp [f]; push_cast; ring
  have hlim := ht.tendsto_div_nhds_zero.sub (tendsto_const_nhds (x := (3/4:ℝ)))
  norm_num at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  try dsimp only
  rw [he, show (∑ j ∈ Finset.range n, g j) = (n:ℝ)^2 from sum_odd n]
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp
  ring

end ConstrainedGinibre.Stage6.Proofs.StirlingLimit
end
