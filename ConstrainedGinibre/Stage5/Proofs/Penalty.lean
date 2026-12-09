module

public import ConstrainedGinibre.Stage5.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage3.Proofs.Basic

/-! Stage 5. Penalty. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage5.Proofs.Penalty

theorem regularised_penalty_bound (p : MixedWall) (z : ℂ) (hz : z ∈ (regularisedMeasure p).support) :
    0 ≤ regularisedQ p.time p.wall z - ‖z‖ ^ 2 ∧
      regularisedQ p.time p.wall z - ‖z‖ ^ 2 ≤ 16 * (p.time : ℝ) * p.radius ^ 2 / ((p.time : ℝ) + 2) ^ 2 := by
  obtain ⟨θ,hθ,hx,_⟩ := (regularisedMeasure_density_support p).2.2.1 ▸ hz
  have hr := Stage3.Proofs.Basic.radius_pos p
  have hs := Stage3.Proofs.Basic.strength_lt_one p
  have ht : 0 ≤ (p.time:ℝ) := p.time.property
  have hd : (0:ℝ) < (p.time:ℝ)+2 := by linarith
  have hb : (p.wall : ℝ) - z.re ≤ 2 * p.radius * (1-p.strength) := by
    rw [hx,boundaryX]
    dsimp only
    have h1 : -2 ≤ Real.cos θ - Real.cos p.angle := by linarith [Real.neg_one_le_cos θ, Real.cos_le_one (p.angle:ℝ)]
    have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hs.le)
    have h3 := mul_nonneg (show 0 ≤ (p.strength:ℝ) from (regStrength p.time).property.1) (le_max_right (Real.cos θ - Real.cos p.angle) 0)
    nlinarith [mul_le_mul_of_nonneg_left (show -2*(1-(p.strength:ℝ)) ≤
      (1-p.strength)*(Real.cos θ-Real.cos p.angle)+p.strength*max (Real.cos θ-Real.cos p.angle) 0 by linarith) hr.le]
  have hbb := max_le hb (by positivity : 0 ≤ 2*p.radius*(1-(p.strength:ℝ)))
  have hpow := sq_le_sq' (by linarith [le_max_right ((p.wall:ℝ)-z.re) 0] : -(2*p.radius*(1-(p.strength:ℝ))) ≤ max ((p.wall:ℝ)-z.re) 0) hbb
  simp only [regularisedQ,quadraticField,wallPenalty,Real.coe_toNNReal _ (mul_nonneg ht (sq_nonneg _)),add_sub_cancel_left]
  refine ⟨mul_nonneg ht (sq_nonneg _),(mul_le_mul_of_nonneg_left hpow ht).trans_eq ?_⟩
  have he : 1-(p.strength:ℝ) = 2/((p.time:ℝ)+2) := by
    apply (eq_div_iff hd.ne').mpr
    simpa [mul_comm,add_comm] using Stage3.Proofs.Basic.strength_identity p
  rw [he]; field_simp [hd.ne']; ring

end ConstrainedGinibre.Stage5.Proofs.Penalty
end
