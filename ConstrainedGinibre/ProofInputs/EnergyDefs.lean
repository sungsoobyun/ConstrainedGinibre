module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sung-Soo Byun, Yong-Woo Lee, Eui Yoo,
   "Confinement transitions in half-space constrained Riesz gases", arXiv:2608.11813 (v1),
   https://arxiv.org/abs/2608.11813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Modified for Stage 10B: selected source declarations, changed imports and ported proofs to Lean 4.37.0-rc2. Google DeepMind, formal-papers-2026, 8cd73ceae7ea5b64c09aafdc37ce69971b5175cc. Apache-2.0 (see LICENSE.DeepMind). -/
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Tactic
@[expose] public noncomputable section
namespace Papers.arxiv_2608_11813
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology RealInnerProductSpace
/-- The `EReal`-valued Riesz interaction kernel `g_s(x)` from Eq. `def of interaction g`:
`g_s(x) = s⁻¹ |x|^{-s}` for `s ≠ 0` (taking `+∞` at `x = 0` when `s > 0`, and `0` at `x = 0`
when `s < 0`), and `g_0(x) = -log |x|` (taking `+∞` at `x = 0`). -/
noncomputable def rieszKernel {d : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EReal :=
  if s = 0 then
    if x = 0 then ⊤ else ((-Real.log ‖x‖ : ℝ) : EReal)
  else if 0 < s then
    if x = 0 then ⊤ else (((1 / s) * ‖x‖ ^ (-s) : ℝ) : EReal)
  else
    (((1 / s) * ‖x‖ ^ (-s) : ℝ) : EReal)

/-- Real-valued part of the Riesz interaction kernel `g_s(x)` (matching `rieszKernel` away from
`x = 0` and everywhere when `s < 0`). -/
noncomputable def rieszKernelReal {d : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if s = 0 then -Real.log ‖x‖ else (1 / s) * ‖x‖ ^ (-s)

/-- Definitional unfolding of `rieszKernelReal`. -/
theorem rieszKernelReal_def {d : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rieszKernelReal s x = if s = 0 then -Real.log ‖x‖ else (1 / s) * ‖x‖ ^ (-s) := by
  rfl

/-- `rieszKernelReal` for `s ≠ 0`. -/
theorem rieszKernelReal_of_ne_zero {d : ℕ} {s : ℝ} (hs : s ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    rieszKernelReal s x = (1 / s) * ‖x‖ ^ (-s) := by
  simp [rieszKernelReal_def, hs]

/-- `rieszKernelReal` for `s = 0`. -/
@[simp]
theorem rieszKernelReal_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    rieszKernelReal 0 x = -Real.log ‖x‖ := by
  simp [rieszKernelReal_def]

/-- `rieszKernel` agrees with `rieszKernelReal` away from `0`. -/
theorem rieszKernel_of_ne_zero {d : ℕ} (s : ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    rieszKernel s x = ((rieszKernelReal s x : ℝ) : EReal) := by
  unfold rieszKernel rieszKernelReal
  split_ifs <;> rfl

/-- `rieszKernel` agrees with `rieszKernelReal` everywhere when `s < 0`. -/
theorem rieszKernel_of_neg {d : ℕ} {s : ℝ} (hs : s < 0) (x : EuclideanSpace ℝ (Fin d)) :
    rieszKernel s x = ((rieszKernelReal s x : ℝ) : EReal) := by
  have hs0 : s ≠ 0 := hs.ne
  have hspos : ¬ (0 < s) := not_lt.mpr hs.le
  simp [rieszKernel, rieszKernelReal, hs0, hspos]

/-- `rieszKernel` equals `⊤` at `0` when `0 ≤ s`. -/
theorem rieszKernel_zero_of_nonneg {d : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    rieszKernel (d := d) s 0 = ⊤ := by
  unfold rieszKernel
  rcases eq_or_lt_of_le hs with rfl | hpos
  · simp
  · simp [hpos.ne', hpos]

/-- Symmetry `g_s(-x) = g_s(x)`. -/
@[simp]
theorem rieszKernel_neg {d : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rieszKernel s (-x) = rieszKernel s x := by
  unfold rieszKernel
  simp [neg_eq_zero, norm_neg]

/-- Symmetry `rieszKernelReal s (-x) = rieszKernelReal s x`. -/
@[simp]
theorem rieszKernelReal_neg {d : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rieszKernelReal s (-x) = rieszKernelReal s x := by
  simp [rieszKernelReal_def, norm_neg]

/-- `rieszKernel s x` is never `⊥`. -/
theorem rieszKernel_ne_bot {d : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rieszKernel s x ≠ ⊥ := by
  unfold rieszKernel
  split_ifs
  · exact top_ne_bot
  · exact EReal.coe_ne_bot _
  · exact top_ne_bot
  · exact EReal.coe_ne_bot _
  · exact EReal.coe_ne_bot _

/-- Canonical Lebesgue integral of an `EReal`-valued function via positive and negative parts:
`∫ₑ f dμ = (∫⁻ f⁺ dμ : EReal) - (∫⁻ f⁻ dμ : EReal)`. -/
noncomputable def erealIntegral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → EReal) : EReal :=
  ((∫⁻ x, (f x).toENNReal ∂μ : ℝ≥0∞) : EReal) - ((∫⁻ x, (-f x).toENNReal ∂μ : ℝ≥0∞) : EReal)

/-- Definitional unfolding of `erealIntegral`. -/
theorem erealIntegral_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → EReal) :
    erealIntegral μ f =
      ((∫⁻ x, (f x).toENNReal ∂μ : ℝ≥0∞) : EReal) -
        ((∫⁻ x, (-f x).toENNReal ∂μ : ℝ≥0∞) : EReal) := by
  rfl

/-- Quadratic external potential `V(x) = C |x|^2` in `EReal`. -/
noncomputable def quadPotential {d : ℕ} (C : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EReal :=
  ((C * ‖x‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `quadPotential`. -/
theorem quadPotential_def {d : ℕ} (C : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    quadPotential C x = ((C * ‖x‖ ^ 2 : ℝ) : EReal) := by
  rfl
noncomputable def rieszEnergy {d : ℕ} (s : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → EReal)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : EReal :=
  erealIntegral (μ.prod μ)
    (fun p ↦ rieszKernel s (p.1 - p.2) + ((1 / 2 : ℝ) : EReal) * (V p.1 + V p.2))

/-- Definitional unfolding of `rieszEnergy`. -/
theorem rieszEnergy_def {d : ℕ} (s : ℝ) (V : EuclideanSpace ℝ (Fin d) → EReal)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    rieszEnergy s V μ =
      erealIntegral (μ.prod μ)
        (fun p ↦ rieszKernel s (p.1 - p.2) + ((1 / 2 : ℝ) : EReal) * (V p.1 + V p.2)) := by
  rfl

/-- The Riesz potential `U_s^μ(y) = ∫ g_s(x - y) dμ(x)` in `EReal`. -/
noncomputable def rieszPotential {d : ℕ} (s : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) : EReal :=
  erealIntegral μ (fun x ↦ rieszKernel s (x - y))

/-- Definitional unfolding of `rieszPotential`. -/
theorem rieszPotential_def {d : ℕ} (s : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) :
    rieszPotential s μ y = erealIntegral μ (fun x ↦ rieszKernel s (x - y)) := by
  rfl

/-- Predicate stating that `μ` is an equilibrium measure for the Riesz energy `I_V`:
`μ` is a probability measure with finite energy minimizing `rieszEnergy s V` over all probability
measures on `EuclideanSpace ℝ (Fin d)`. -/
def IsRieszEquilibriumMeasure {d : ℕ} (s : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → EReal)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsProbabilityMeasure μ ∧
    rieszEnergy s V μ ≠ ⊤ ∧
    ∀ ν : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure ν →
      rieszEnergy s V μ ≤ rieszEnergy s V ν

/-- Definitional characterization of `IsRieszEquilibriumMeasure`. -/
theorem isRieszEquilibriumMeasure_iff {d : ℕ} (s : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → EReal) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsRieszEquilibriumMeasure s V μ ↔
      IsProbabilityMeasure μ ∧
        rieszEnergy s V μ ≠ ⊤ ∧
        ∀ ν : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure ν →
          rieszEnergy s V μ ≤ rieszEnergy s V ν := by
  rfl
end Papers.arxiv_2608_11813
end
