module

public import ConstrainedGinibre.ProofInputs.GinibrePoincare.Analysis.SelectedMatrixCoordinates
public import ConstrainedGinibre.ProofInputs.GinibrePoincare.Analysis.MatrixSchurDensity
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Operator BigOperators NNReal
namespace GinibrePoincare
noncomputable section
set_option backward.isDefEq.respectTransparency false

@[simp] theorem matrixRealCoordinates_entry (n : ℕ) (x : MatrixRealIndex n → ℝ)
    (i j : Fin n) :
    matrixRealCoordinates n x i j = (x ⟨i, ⟨j, 0⟩⟩ : ℂ) +
      (x ⟨i, ⟨j, 1⟩⟩ : ℂ) * Complex.I := by
  simp [matrixRealCoordinates, gaussianCurryEquiv, ContinuousLinearEquiv.piCongrRight,
    LinearEquiv.piCurry, Equiv.piCurry, Sigma.curry, Complex.basisOneI,
    Complex.equivRealProdCLM, Complex.equivRealProd]

theorem matrixRealCoordinates_HS (n : ℕ) (x : MatrixRealIndex n → ℝ) :
    matrixHSNormSq (matrixRealCoordinates n x) = ∑ p, (x p)^2 := by
  rw [matrixHSNormSq_eq_sum]
  simp_rw [matrixRealCoordinates_entry, Complex.normSq_apply]
  simp [Fintype.sum_sigma, Fin.sum_univ_two, pow_two]

/-- Unitary conjugation in actual real matrix entry coordinates. -/
def matrixUnitaryRealMap {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) :
    (MatrixRealIndex n → ℝ) →L[ℝ] (MatrixRealIndex n → ℝ) :=
  (matrixRealCoordinates n).symm.toContinuousLinearMap.comp
    ((((ContinuousLinearMap.mul ℂ (Matrix (Fin n) (Fin n) ℂ)).flip Uᴴ).comp
      ((ContinuousLinearMap.mul ℂ (Matrix (Fin n) (Fin n) ℂ)) U)).restrictScalars ℝ |>.comp
        (matrixRealCoordinates n).toContinuousLinearMap)

theorem matrixUnitaryRealMap_apply {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (x : MatrixRealIndex n → ℝ) :
    matrixUnitaryRealMap U x = (matrixRealCoordinates n).symm
      (U * Matrix.of (matrixRealCoordinates n x) * Uᴴ) := by
  simp only [matrixUnitaryRealMap, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars, ContinuousLinearMap.flip_apply]
  rfl

theorem matrixUnitaryRealMap_sum_sq {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (x : MatrixRealIndex n → ℝ) :
    ∑ p, (matrixUnitaryRealMap U x p)^2 = ∑ p, (x p)^2 := by
  rw [← matrixRealCoordinates_HS n, matrixUnitaryRealMap_apply,
    ContinuousLinearEquiv.apply_symm_apply, matrixHSNormSq_unitary_conjugation n _ U hU]
  exact matrixRealCoordinates_HS n x

def matrixUnitaryEuclideanMap {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) :
    EuclideanSpace ℝ (MatrixRealIndex n) →ₗ[ℝ] EuclideanSpace ℝ (MatrixRealIndex n) :=
  (WithLp.linearEquiv 2 ℝ (MatrixRealIndex n → ℝ)).symm.toLinearMap.comp
    ((matrixUnitaryRealMap U).toLinearMap.comp
      (WithLp.linearEquiv 2 ℝ (MatrixRealIndex n → ℝ)).toLinearMap)

def matrixUnitaryEuclideanIsometry {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    EuclideanSpace ℝ (MatrixRealIndex n) →ₗᵢ[ℝ] EuclideanSpace ℝ (MatrixRealIndex n) where
  toLinearMap := matrixUnitaryEuclideanMap U
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact matrixUnitaryRealMap_sum_sq U hU (WithLp.ofLp x)

def matrixUnitaryConjugation {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) :
    (Fin n → Fin n → ℂ) →L[ℝ] (Fin n → Fin n → ℂ) :=
  (matrixRealCoordinates n).toContinuousLinearMap.comp
    ((matrixUnitaryRealMap U).comp (matrixRealCoordinates n).symm.toContinuousLinearMap)

theorem matrixUnitaryConjugation_apply {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (A : Fin n → Fin n → ℂ) :
    matrixUnitaryConjugation U A = U * Matrix.of A * Uᴴ := by
  simp only [matrixUnitaryConjugation, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, matrixUnitaryRealMap_apply,
    ContinuousLinearEquiv.apply_symm_apply]


end
end GinibrePoincare
