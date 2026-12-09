module

public import ConstrainedGinibre.Stage6.Definitions
public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! Stage 6. Spectral. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre.Stage6.Proofs.Spectral

open Polynomial

theorem label_multiset (s : Multiset ℂ) (N : ℕ) (hs : s.card = N) :
    ∃ z : Fin N → ℂ, (s.map (fun x => X - C x)).prod = ∏ i, (X - C (z i)) := by
  subst N
  induction s using Quotient.inductionOn with
  | _ l =>
    change ∃ z : Fin l.length → ℂ, (l.map (fun x => X - C x)).prod = ∏ i, (X - C (z i))
    refine ⟨l.get, ?_⟩
    rw [← Fin.prod_ofFn]
    simpa only [List.ofFn_get, Function.comp_def] using
      (congrArg List.prod (List.map_ofFn (f := l.get) (g := fun x => X - C x)))

theorem label_matrix {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    ∃ z : Fin N → ℂ, M.charpoly = ∏ i, (X - C (z i)) := by
  have h := IsAlgClosed.splits M.charpoly
  obtain ⟨z, hz⟩ := label_multiset M.charpoly.roots N (by
    simpa using h.natDegree_eq_card_roots.symm)
  exact ⟨z, (h.eq_prod_roots_of_monic M.charpoly_monic).trans hz⟩

theorem spectrum_eq_range {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} {z : Fin N → ℂ}
    (hz : M.charpoly = ∏ i, (X - C (z i))) : spectrum ℂ M = Set.range z := by
  ext w
  simp [Matrix.mem_spectrum_iff_isRoot_charpoly, IsRoot, hz, eval_prod, sub_eq_zero, Finset.prod_eq_zero_iff, Set.mem_range, eq_comm (a := z _)]

theorem event_all (N : ℕ) : spectralEvent N univ = univ := by
  apply Set.eq_univ_of_forall
  intro M
  obtain ⟨z, h⟩ := label_matrix (Matrix.of M)
  exact ⟨z, mem_univ _, h⟩

theorem event_wall (N : ℕ) (a : ℝ) :
    spectralEvent N (allIn N (hardHalfPlane a)) = matrixHalfPlane N a := by
  ext M
  constructor
  · rintro ⟨z, hz, hp⟩
    change spectrum ℂ (Matrix.of M) ⊆ hardHalfPlane a
    rw [spectrum_eq_range hp]
    exact Set.range_subset_iff.mpr hz
  · intro hm
    obtain ⟨z, hp⟩ := label_matrix (Matrix.of M)
    refine ⟨z, ?_, hp⟩
    exact Set.range_subset_iff.mp ((spectrum_eq_range hp) ▸ hm : Set.range z ⊆ hardHalfPlane a)

theorem spectral_closed_measurable (N : ℕ) {S : Set (Fin N → ℂ)} (hS : IsClosed S) :
    MeasurableSet (spectralEvent N S) := by
  let T : Set ((Fin N → Fin N → ℂ) × (Fin N → ℂ)) := {v | v.2 ∈ S ∧ (Matrix.of v.1).charpoly = ∏ i, (X - C (v.2 i))}
  have hT : IsClosed T := by
    have he (w : ℂ) : IsClosed {v : (Fin N → Fin N → ℂ) × (Fin N → ℂ) | (Matrix.scalar _ w - Matrix.of v.1).det =
        ∏ i, (w - v.2 i)} := by
      apply isClosed_eq
      · apply Continuous.matrix_det
        exact continuous_const.sub continuous_fst
      · fun_prop
    convert (hS.preimage (continuous_snd (X := Fin N → Fin N → ℂ))).inter (isClosed_iInter he) using 1
    ext v
    simp only [T, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter]
    apply and_congr_right
    intro _
    constructor
    · intro h w
      simpa [Matrix.eval_charpoly, eval_prod] using congrArg (Polynomial.eval w) h
    · intro h
      exact Polynomial.funext fun w => by simpa [Matrix.eval_charpoly, eval_prod] using h w
  have ht := (isSigmaCompact_iff_sigmaCompactSpace.mpr hT.sigmaCompactSpace).image continuous_fst
  obtain ⟨C, hC, eq⟩ := ht
  have hE : spectralEvent N S = Prod.fst '' T := by
    ext M
    constructor
    · rintro ⟨z, hz, hp⟩
      exact ⟨(M,z), ⟨hz,hp⟩, rfl⟩
    · rintro ⟨⟨M,z⟩, ⟨hz,hp⟩, rfl⟩
      exact ⟨z,hz,hp⟩
  rw [hE, ← eq]
  exact MeasurableSet.iUnion fun n => (hC n).isClosed.measurableSet

theorem measurable_wall (N : ℕ) (a : ℝ) : MeasurableSet (matrixHalfPlane N a) := by
  rw [← event_wall]
  apply spectral_closed_measurable
  have he : allIn N (hardHalfPlane a) = ⋂ i : Fin N, (fun z : Fin N → ℂ => z i) ⁻¹' hardHalfPlane a := by ext z; simp [allIn]
  rw [he]
  exact isClosed_iInter fun i => (hardHalfPlane_admissible a).1.preimage (continuous_apply i)

end ConstrainedGinibre.Stage6.Proofs.Spectral
end
