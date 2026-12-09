module

public import ConstrainedGinibre.ProofInputs.GinibrePoincare.Analysis.MatrixGaussianMeasure
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section
open MeasureTheory
namespace GinibrePoincare
noncomputable section
set_option backward.isDefEq.respectTransparency false

def gaussianCurryEquiv (I : Type*) (J : I → Type*) [Fintype I] [∀ i, Fintype (J i)] :
    ((Sigma J) → ℝ) ≃L[ℝ] (∀ i, J i → ℝ) where
  __ := LinearEquiv.piCurry ℝ (fun _ _ => ℝ)
  continuous_toFun := by
    change Continuous (fun x : Sigma J → ℝ => fun i j => x ⟨i, j⟩)
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact continuous_apply (⟨i, j⟩ : Sigma J)
  continuous_invFun := by
    change Continuous (fun x : ∀ i, J i → ℝ => fun p : Sigma J => x p.1 p.2)
    apply continuous_pi
    intro p
    exact (continuous_apply p.2).comp (continuous_apply p.1)

abbrev MatrixRealIndex (n : ℕ) := Σ _ : Fin n, Σ _ : Fin n, Fin 2

def matrixRealCoordinates (n : ℕ) :
    (MatrixRealIndex n → ℝ) ≃L[ℝ] (Fin n → Fin n → ℂ) :=
  (gaussianCurryEquiv (Fin n) (fun _ => Σ _ : Fin n, Fin 2)).trans
    (ContinuousLinearEquiv.piCongrRight (fun _ : Fin n =>
      (gaussianCurryEquiv (Fin n) (fun _ => Fin 2)).trans
        (ContinuousLinearEquiv.piCongrRight (fun _ : Fin n =>
          Complex.basisOneI.equivFun.toContinuousLinearEquiv.symm))))


end
end GinibrePoincare
