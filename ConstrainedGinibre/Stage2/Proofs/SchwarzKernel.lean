module

public import ConstrainedGinibre.Stage2.Definitions
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Tactic

/-! Proofs for the SchwarzKernel results of Stage 2. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre.Stage2.Proofs.SchwarzKernel

local notation "unitAt" => circleMap (0 : ℂ) 1
local notation "kernelAt" => fun (w : ℂ) (v : ℝ) => (w + unitAt v) / (w - unitAt v)

theorem schwarzKernel_series (w : openExterior) :
    TendstoUniformly (fun (N : ℕ) (v : ℝ) =>
      1 + 2 * ∑ n ∈ Finset.range N, (unitAt v / (w : ℂ)) ^ (n+1))
      (kernelAt w) atTop := by
  let z := fun v : ℝ => unitAt v / (w:ℂ)
  let r := ‖(w:ℂ)‖⁻¹
  have hw : 1 < ‖(w:ℂ)‖ := w.property
  have hw₀ : (w:ℂ) ≠ 0 := by intro h; norm_num [h] at hw
  have hr : r < 1 := inv_lt_one_of_one_lt₀ hw
  have hn (v : ℝ) : ‖z v‖ = r := by simp [z, r, norm_div, norm_circleMap_zero]
  have hb (v : ℝ) : unitAt v ≠ (w:ℂ) := by
    intro h
    rw [← h, norm_circleMap_zero] at hw
    norm_num at hw
  have hs := summable_geometric_of_lt_one (show 0 ≤ r by positivity) hr
  have hU := tendstoUniformly_tsum_nat ((summable_nat_add_iff 1).mpr hs)
    (f := fun (n : ℕ) (v : ℝ) => (z v)^(n+1))
    (fun n v => (show ‖z v ^ (n+1)‖ ≤ r^(n+1) by rw [norm_pow, hn]))
  have hval (v : ℝ) : 1 + 2 * (∑' n : ℕ, z v ^ (n+1)) = kernelAt (w:ℂ) v := by
    have hh := ((hasSum_geometric_of_norm_lt_one ((hn v).trans_lt hr)).mul_right (z v)).tsum_eq
    simp only [← pow_succ] at hh
    rw [hh]
    dsimp [z]
    have hdiff := sub_ne_zero.mpr (hb v).symm
    field_simp
    ring
  have hcont : UniformContinuous (fun x : ℂ => 1 + 2*x) := by
    simpa [two_mul] using uniformContinuous_const.add (uniformContinuous_id.add uniformContinuous_id :
      UniformContinuous (fun x : ℂ => x+x))
  simpa only [Function.comp_def, hval] using hcont.comp_tendstoUniformly hU

end ConstrainedGinibre.Stage2.Proofs.SchwarzKernel
end
