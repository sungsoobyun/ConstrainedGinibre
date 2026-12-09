module

public import ConstrainedGinibre.Stage5.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage5.Proofs.RobinLimit

/-! Stage 5. ParamLimit. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage5.Proofs.ParamLimit

theorem angle (q : QParam) :
    Tendsto (fun p : MixedWall => (p.angle:ℝ)) (fixedWallFilter q) (𝓝 (qAngle q:ℝ)) := by
  let α : OpenAngle := ⟨(qAngle q:ℝ),(qAngle_spec q).1⟩
  have hm : qWall q ∈ mixedWalls hardStrength := by
    have h := qWall_strictMono_bijOn.2.mapsTo (mem_univ q)
    norm_num [mixedWalls,hardStrength] at ⊢
    exact h
  let a : mixedWalls hardStrength := ⟨qWall q,hm⟩
  have he : α = angleAtWall hardStrength a := (angleAtWall_spec _ _ _).mp (qParam_eq_angular q).2.symm
  apply tendsto_def.mpr
  intro U hU
  have H := regularised_parameters_tendsto a (Prod.fst ⁻¹' U) (by
    rw [← he]; exact continuous_fst.continuousAt.preimage_mem_nhds hU)
  filter_upwards [(Path.time_tendsto q).eventually H,Path.wall_eventually q] with p hp hw
  obtain ⟨h,hp⟩ := hp
  obtain ⟨hm,eq⟩ := Geometry.atWall_eq q p hw
  rw [← eq]
  exact hp

theorem strength (q : QParam) : Tendsto MixedWall.strength (fixedWallFilter q) (𝓝 1) := by
  have hd : Tendsto (fun p : MixedWall => (p.time:ℝ)+2) (fixedWallFilter q) atTop :=
    tendsto_atTop_mono (fun p => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)) (RobinLimit.timeReal q)
  have H := (tendsto_const_nhds (x := (1:ℝ))).sub ((tendsto_const_nhds (x := (2:ℝ))).div_atTop hd)
  rw [sub_zero] at H
  apply H.congr
  intro p
  change 1-2/((p.time:ℝ)+2) = (p.time:ℝ)/(p.time+2)
  have ht := p.time.property
  field_simp [show (p.time:ℝ)+2 ≠ 0 by change 0 ≤ (p.time:ℝ) at ht; linarith]; ring

theorem constantTerm (q : QParam) :
    Tendsto MixedWall.constantTerm (fixedWallFilter q) (𝓝 (2*(qWall q-qRadius q*(q:ℝ)))) := by
  have h := (((tendsto_const_nhds (x := (2:ℝ))).mul (strength q)).mul (Geometry.radius_tendsto q)).mul
    ((((tendsto_const_nhds (x := (1:ℝ))).sub ((angle q).div_const Real.pi)).mul ((Real.continuous_cos.tendsto _).comp (angle q))).add (((Real.continuous_sin.tendsto _).comp (angle q)).div_const Real.pi))
  convert h using 2 <;> try rfl
  rw [show qWall q = qRadius q * ((1+1-(qAngle q:ℝ)/Real.pi)*Real.cos (qAngle q)+1/Real.pi*Real.sin (qAngle q)) by
    rw [(qParam_eq_angular q).2,(qParam_eq_angular q).1]; simp [angularWall,hardStrength]]
  rw [(qAngle_spec q).2]; ring

theorem id_integrable {μ : Measure ℂ} [IsFiniteMeasure μ] (h : IsCompact μ.support) :
    Integrable (fun z : ℂ => z) μ := by
  have hi := continuous_id.continuousOn.integrableOn_compact (μ := μ) h
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem (μ := μ) (s := μ.support) Measure.support_mem_ae] at hi

end ConstrainedGinibre.Stage5.Proofs.ParamLimit
end
