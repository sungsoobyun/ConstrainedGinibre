module

public import ConstrainedGinibre.Stage3.Definitions
public import ConstrainedGinibre.Stage3.Proofs.Density
public import Mathlib.Tactic

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage3.Proofs.FarField

open Density

theorem inverse_error {z w : ℂ} {R : ℝ} (hr : 0 < R) (hw : ‖w‖ ≤ R) (hz : 2*R < ‖z‖) :
    ‖(z-w)⁻¹ - z⁻¹‖ ≤ 2*R/(‖z‖^2) := by
  have hl : ‖z‖ ≤ ‖z-w‖ + ‖w‖ := by convert norm_add_le (z-w) w using 1; rw [sub_add_cancel]
  have hz' : 0 < ‖z‖ := by linarith
  have hd : 0 < ‖z-w‖ := by linarith
  rw [show (z-w)⁻¹ - z⁻¹ = w/((z-w)*z) by field_simp [norm_pos_iff.mp hd, norm_pos_iff.mp hz']; ring,
    norm_div, norm_mul]
  apply (div_le_div_iff₀ (mul_pos hd hz') (sq_pos_of_pos hz')).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg ‖z‖),
    mul_le_mul_of_nonneg_right (show ‖z‖ ≤ 2*‖z-w‖ by linarith) (mul_nonneg hr.le hz'.le)]

theorem regularisedCauchy_asymptotic (p : MixedWall) :
    (fun z : ℂ => regularisedCauchy p z - (((regularisedMeasure p) univ).toReal : ℂ) / z)
      =O[cocompact ℂ] (fun z : ℂ => (z ^ 2)⁻¹) := by
  let μ := regularisedMeasure p
  let m := (μ univ).toReal
  obtain ⟨R,hR,hB⟩ := (compact_region p).isBounded.exists_pos_norm_le
  have hm := regularisedMeasure_density_support p
  haveI : IsFiniteMeasure μ := hm.2.1
  have hS : ∀ᵐ w ∂μ, w ∈ filledRegion p := by rw [← hm.2.2.1]; exact Measure.support_mem_ae
  apply Asymptotics.IsBigO.of_bound (2*R*m)
  filter_upwards [tendsto_norm_cocompact_atTop (Ioi_mem_atTop (2*R))] with z hz
  change 2*R < ‖z‖ at hz
  have hn : ∀ᵐ w ∂μ, w ∈ ({z}ᶜ : Set ℂ) := by
    filter_upwards [hS] with w hw
    rintro (rfl : w = z)
    linarith [hB w hw]
  have hb : ∀ᵐ w ∂μ, ‖(z-w)⁻¹ - z⁻¹‖ ≤ 2*R/‖z‖^2 :=
    hS.mono fun w hw => inverse_error hR (hB w hw) hz
  have he : Integrable (fun w : ℂ => (z-w)⁻¹ - z⁻¹) μ :=
    (MemLp.of_bound (p := 1) (by fun_prop) _ hb).integrable le_rfl
  have hfirst : Integrable (fun w : ℂ => (z-w)⁻¹) μ := by
    apply (he.add (integrable_const (z⁻¹))).congr
    exact ae_of_all _ fun w => sub_add_cancel _ _
  have hid : regularisedCauchy p z - (m:ℂ)/z = ∫ w, (z-w)⁻¹ - z⁻¹ ∂μ := by
    rw [integral_sub hfirst (integrable_const _), integral_const]
    change (∫ w in ({z}ᶜ : Set ℂ), (z-w)⁻¹ ∂μ) - _ = _
    rw [Measure.restrict_eq_self_of_ae_mem hn]
    simp [m, Measure.real, Complex.real_smul, div_eq_mul_inv]
  change ‖regularisedCauchy p z - (m:ℂ)/z‖ ≤ _
  rw [hid, norm_inv, norm_pow]
  exact (norm_integral_le_of_norm_le_const hb).trans_eq (by dsimp [m,Measure.real]; ring)

end ConstrainedGinibre.Stage3.Proofs.FarField
end
