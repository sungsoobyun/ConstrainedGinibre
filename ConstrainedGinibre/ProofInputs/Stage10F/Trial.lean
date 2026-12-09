module

public import ConstrainedGinibre.ProofInputs.Stage10F.Discrete
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace Stage10F
open ConstrainedGinibre

theorem twice_sum_lt {n : ℕ} (f : Fin n → Fin n → ℝ) (hs : ∀ i j, f i j = f j i) :
    2 * (∑ i, ∑ j ∈ Finset.univ.filter (i < ·), f i j) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, f i j := by
  classical
  simp only [Finset.sum_filter, two_mul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [← Finset.sum_add_distrib, show Finset.univ.erase i = Finset.univ.filter (· ≠ i) by ext j; simp]
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl; intro j _
  rcases lt_trichotomy i j with h|rfl|h
  · simp [h, not_lt.mpr h.le, h.ne, h.ne', hs]
  · simp
  · simp [h, not_lt.mpr h.le, h.ne, h.ne', hs]

theorem logWeight_eq {n : ℕ} (z : Fin n → ℂ) :
    logWeight z = (∑ i, ∑ j ∈ Finset.univ.erase i, logDist (z i,z j)) -
      (n : ℝ) * ∑ i, moment (z i) := by
  unfold logWeight
  rw [twice_sum_lt (fun i j => logDist (z i,z j)) (fun i j => by simp [logDist, norm_sub_rev])]

theorem expect_logWeight {n : ℕ} (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hL : Integrable logDist (μ.prod μ)) (hQ : Integrable moment μ) :
    Integrable (@logWeight n) (Measure.pi (fun _ => μ)) ∧
    (∫ z, logWeight z ∂Measure.pi (fun _ : Fin n => μ)) =
      (n : ℝ) * (n - 1 : ℕ) * (∫ p, logDist p ∂μ.prod μ) -
      (n : ℝ)^2 * (∫ z, moment z ∂μ) := by
  classical
  let P := Measure.pi (fun _ : Fin n => μ)
  have hp (i j : Fin n) (hj : j ∈ Finset.univ.erase i) :
      Integrable (fun z : Fin n → ℂ => logDist (z i,z j)) P :=
    (pairPreserving μ (Finset.ne_of_mem_erase hj).symm).integrable_comp_of_integrable hL
  have hq (i : Fin n) : Integrable (fun z : Fin n → ℂ => moment (z i)) P :=
    (measurePreserving_eval (fun _ : Fin n => μ) i).integrable_comp_of_integrable hQ
  have ep (i j : Fin n) (hj : j ∈ Finset.univ.erase i) :
      (∫ z, logDist (z i,z j) ∂P) = ∫ p, logDist p ∂μ.prod μ :=
    by
      have m := pairPreserving μ (Finset.ne_of_mem_erase hj).symm
      rw [← m.map_eq, integral_map m.measurable.aemeasurable (logDist_meas.aestronglyMeasurable)]
  have eq (i : Fin n) : (∫ z, moment (z i) ∂P) = ∫ z, moment z ∂μ :=
    by
      have m := measurePreserving_eval (fun _ : Fin n => μ) i
      rw [← m.map_eq, integral_map m.measurable.aemeasurable moment_meas.aestronglyMeasurable]
  rw [show (@logWeight n) = fun z => _ from funext logWeight_eq]
  have hs := integrable_finsetSum Finset.univ (fun i _ => integrable_finsetSum _ (hp i))
  have ht := integrable_finsetSum Finset.univ (fun i _ => hq i)
  refine ⟨hs.sub (ht.const_mul _), ?_⟩
  rw [integral_sub hs (ht.const_mul _), integral_const_mul, integral_finsetSum _ (fun i _ => hq i),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (hp i))]
  simp_rw [integral_finsetSum _ (hp _)]
  simp only [Finset.sum_congr rfl (ep _), eq, Finset.sum_const, nsmul_eq_mul,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  ring

end Stage10F
end
