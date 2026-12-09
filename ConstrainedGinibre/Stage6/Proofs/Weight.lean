module

public import ConstrainedGinibre.Stage6.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage6.Proofs.Gaussian
public import Mathlib.MeasureTheory.Integral.Pi

/-! Stage 6. Weight. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre.Stage6.Proofs.Weight

theorem continuous_weight (N : ℕ) : Continuous (ginibreWeight N) := by
  unfold ginibreWeight
  fun_prop

theorem weight_nonneg (N : ℕ) (z : Fin N → ℂ) : 0 ≤ ginibreWeight N z := by
  unfold ginibreWeight
  positivity

def envelope (z : ℂ) := 3 * Real.exp (‖z‖ ^ 2 / 4)

theorem envelope_one (z : ℂ) : 1 ≤ envelope z := by
  unfold envelope
  have := Real.add_one_le_exp (‖z‖ ^ 2 / 4)
  nlinarith [sq_nonneg ‖z‖]

theorem pair_bound (z w : ℂ) : ‖z - w‖ ^ 2 ≤ envelope z * envelope w := by
  have ht := norm_sub_le z w
  have hsq := pow_le_pow_left₀ (norm_nonneg (z-w)) ht 2
  unfold envelope
  rw [show 3 * Real.exp (‖z‖^2/4) * (3 * Real.exp (‖w‖^2/4)) =
    9 * Real.exp (‖z‖^2/4 + ‖w‖^2/4) by rw [Real.exp_add]; ring]
  nlinarith [Real.add_one_le_exp (‖z‖^2/4 + ‖w‖^2/4), sq_nonneg (‖z‖-‖w‖)]

theorem weight_bound (N : ℕ) (z : Fin N → ℂ) :
    ginibreWeight N z ≤ ∏ i, ((3:ℝ) ^ (2*N) * Real.exp (-((N:ℝ)/2) * ‖z i‖^2)) := by
  let g (i : Fin N) := envelope (z i)
  have hg (i : Fin N) : 1 ≤ g i := envelope_one _
  have hrow (i : Fin N) : (∏ j ∈ Finset.univ.filter (i < ·), ‖z i-z j‖^2) ≤
      ∏ j, g i * g j := by
    apply le_trans (Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun j _ => pair_bound _ _))
    exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.filter_subset _ _) (fun j _ =>
      mul_nonneg (zero_le_one.trans (hg i)) (zero_le_one.trans (hg j))) (fun j _ _ => one_le_mul_of_one_le_of_one_le (hg i) (hg j))
  have hprod := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => Finset.prod_nonneg (fun _ _ => sq_nonneg _)) (fun i _ => hrow i)
  have he : (∏ i : Fin N, ∏ j : Fin N, g i * g j) = ∏ i, (g i) ^ (2*N) := by
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow, two_mul, pow_add]
  unfold ginibreWeight
  apply le_trans (mul_le_mul_of_nonneg_right (hprod.trans_eq he) (Finset.prod_nonneg (fun i _ => (Real.exp_pos _).le)))
  rw [← Finset.prod_mul_distrib]
  apply le_of_eq
  apply Finset.prod_congr rfl
  intro i _
  dsimp [g, envelope]
  rw [mul_pow, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 2
  push_cast
  ring

theorem integrable_weight (N : ℕ) (hN : 0 < N) : Integrable (ginibreWeight N) (configArea N) := by
  let : IsLocallyFiniteMeasure normalisedArea := volume.isLocallyFiniteMeasure_smul ENNReal.ofReal_ne_top
  have h : 0 < (N:ℝ)/2 := by exact_mod_cast (by positivity : 0 < (N:ℝ)/2)
  have hi := Integrable.fintype_prod (μ := fun _ : Fin N => normalisedArea)
    (f := fun _ z => (3:ℝ)^(2*N) * Real.exp (-((N:ℝ)/2) * ‖z‖^2))
    (fun _ => ((Gaussian.gaussian_integrable h).const_mul _).smul_measure ENNReal.ofReal_ne_top)
  apply hi.mono' (continuous_weight N).aestronglyMeasurable
  exact ae_of_all _ fun z => by simpa only [Real.norm_of_nonneg (weight_nonneg N z)] using weight_bound N z

end ConstrainedGinibre.Stage6.Proofs.Weight
end
