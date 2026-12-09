module

public import ConstrainedGinibre.Stage7.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage4.Proofs.Fubini
public import ConstrainedGinibre.Stage4.Proofs.Levels

/-! Stage 7. Geometry. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre.Stage7.Proofs.Geometry

open Stage4.Proofs
open ConstrainedGinibre.Proofs.Coordinates (qRadius_pos)

def H (q : QParam) (h : ℝ) := hardHeight q ((q:ℝ) + h/qRadius q)

theorem H_cont (q : QParam) : Continuous (H q) :=
  (Levels.height_cont q).comp (continuous_const.add (continuous_id.div_const _))

theorem H_zero (q : QParam) : H q 0 = contactHeight q := by
  simpa [H,hardHeight] using (height_endpoints_contact q).2.1

theorem width_pos (q : QParam) : 0 < qRadius q * (1-(q:ℝ)) := mul_pos (qRadius_pos q) (sub_pos.mpr q.property.2)

theorem bulk_mem (q : QParam) (h y : ℝ) :
    Complex.mk (qWall q+h) y ∈ hardBulk q ↔ 0 < h ∧ h < qRadius q*(1-(q:ℝ)) ∧ |y| < H q h := by
  simp [hardBulk,H]

theorem arc_frontier (q : QParam) {h : ℝ} (h₀ : 0 < h) (h₁ : h < qRadius q*(1-(q:ℝ)))
    (hY : 0 < H q h) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    freeBoundaryArc q s h ∈ frontier (hardBulk q) := by
  let f := Complex.mk (qWall q+h)
  have hf : Continuous f := Fubini.continuous_mk continuous_const continuous_id
  have hsub : Ioo (-H q h) (H q h) ⊆ f ⁻¹' closure (hardBulk q) := by
    intro y hy; exact subset_closure ((bulk_mem q h y).mpr ⟨h₀,h₁,abs_lt.mpr hy⟩)
  have hc := closure_minimal hsub (isClosed_closure.preimage hf)
  rw [closure_Ioo (by linarith : -H q h ≠ H q h)] at hc
  rw [frontier, (hardBulk_slice q).1.interior_eq]
  change f (s*H q h) ∈ closure (hardBulk q) ∧ f (s*H q h) ∉ hardBulk q
  constructor
  · apply hc
    rcases hs with rfl|rfl <;> constructor <;> linarith
  · rw [show f (s*H q h) ∈ hardBulk q ↔ _ from bulk_mem q h _]
    rcases hs with rfl|rfl <;> simp [abs_of_pos hY]

theorem wall_frontier (q : QParam) {y : ℝ} (hy : |y| < contactHeight q) :
    Complex.mk (qWall q) y ∈ frontier (hardBulk q) := by
  have hH := (H_cont q).continuousAt (x := 0)
  have hnear : ∀ᶠ h in 𝓝[>] (0:ℝ), |y| < H q h :=
    (hH.eventually (lt_mem_nhds (by rwa [H_zero] : |y| < H q 0))).filter_mono nhdsWithin_le_nhds
  have hcurve : Tendsto (fun h : ℝ => Complex.mk (qWall q+h) y) (𝓝[>] 0) (𝓝 (Complex.mk (qWall q) y)) := by
    simpa using ((Fubini.continuous_mk (continuous_const.add continuous_id) (continuous_const (y := y))).continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [frontier, (hardBulk_slice q).1.interior_eq]
  refine ⟨mem_closure_of_tendsto hcurve ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT (width_pos q), hnear] with h hi hh
    exact (bulk_mem q h y).mpr ⟨hi.1,hi.2,hh⟩
  · intro h; exact lt_irrefl _ h.1

theorem adjacent (q : QParam) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), freeBoundaryArc q s h ∈ frontier (hardBulk q) ∧
      freeBoundaryArc q s 0 + h • ((-s) • Complex.I) ∈ frontier (hardBulk q) := by
  have hy := (height_endpoints_contact q).2.2
  have ho : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < H q h :=
    (((H_cont q).continuousAt (x := 0)).eventually (lt_mem_nhds (by rwa [H_zero] : 0 < H q 0))).filter_mono nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsGT (width_pos q), Ioo_mem_nhdsGT hy, ho] with h hw hh hp
  refine ⟨arc_frontier q hw.1 hw.2 hp hs, ?_⟩
  have he : freeBoundaryArc q s 0 + h • ((-s) • Complex.I) = Complex.mk (qWall q) (s*(contactHeight q-h)) := by
    change Complex.mk (qWall q+0) (s*H q 0) + _ = _
    rw [H_zero]
    apply Complex.ext <;> simp [Complex.real_smul] <;> ring
  rw [he]
  apply wall_frontier
  rw [abs_mul, show |s| = 1 by rcases hs with rfl|rfl <;> norm_num,one_mul,abs_of_pos (sub_pos.mpr hh.2)]
  linarith [hh.1]

end ConstrainedGinibre.Stage7.Proofs.Geometry
end
