module

public import ConstrainedGinibre.Stage5.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage5.Proofs.ParamLimit
public import ConstrainedGinibre.Stage5.Proofs.RobinCircle
public import ConstrainedGinibre.Stage5.Proofs.BoundaryMean
public import ConstrainedGinibre.Stage5.Proofs.RobinMean
public import ConstrainedGinibre.Stage5.Frozen.BoundaryPointNormSqMean
public import ConstrainedGinibre.Stage5.Frozen.HardBoundarySquareMean
public import ConstrainedGinibre.Stage5.Frozen.HardEulerLagrangeRobinLimit

open ConstrainedGinibre.Conditional

/-! Stage 5. Modified. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage5.Proofs.Modified

theorem square_limit (q : QParam) :
    Tendsto (fun p : MixedWall => ∫ t in (0:ℝ)..Real.pi,(boundaryX p t)^2) (fixedWallFilter q)
      (𝓝 (∫ t in (0:ℝ)..Real.pi,(hardSliceX q (Real.cos t))^2)) := by
  let f := fun u : ℝ × ℝ × ℝ => fun t : ℝ =>
    (qWall q+u.2.2*((1-u.1)*(Real.cos t-Real.cos u.2.1)+u.1*max (Real.cos t-Real.cos u.2.1) 0))^2
  have hf : Continuous f.uncurry := by dsimp [Function.uncurry,f]; fun_prop
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hf 0 Real.pi
  have h := (hi.tendsto (1,(qAngle q:ℝ),qRadius q)).comp
    ((ParamLimit.strength q).prodMk_nhds ((ParamLimit.angle q).prodMk_nhds (Geometry.radius_tendsto q)))
  have he : (∫ t in (0:ℝ)..Real.pi, f (1,(qAngle q:ℝ),qRadius q) t) = ∫ t in (0:ℝ)..Real.pi,(hardSliceX q (Real.cos t))^2 := by
    simp [f,hardSliceX,(qAngle_spec q).2]
  rw [he] at h
  apply h.congr'
  filter_upwards [Path.wall_eventually q] with p hp
  simp [f,boundaryX,hp,Function.comp_def]

theorem mean_const (c : ℝ) : circularMean (fun _ => c) = c := by
  simp [circularMean]; field_simp [Real.pi_ne_zero]

theorem mean_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (h : ∀ t, f t ≤ g t) :
    circularMean f ≤ circularMean g := by
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (2*Real.pi)⁻¹)
  exact intervalIntegral.integral_mono (by positivity) (hf.intervalIntegrable ..) (hg.intervalIntegrable ..) h

theorem mean_penalty (p : MixedWall) :
    let d := circularMean (fun t => regularisedQ p.time p.wall (boundaryPoint p t))-circularMean (fun t => ‖boundaryPoint p t‖^2)
    0 ≤ d ∧ d ≤ 16*p.radius^2/((p.time:ℝ)+2) := by
  let f := fun t => regularisedQ p.time p.wall (boundaryPoint p t)
  let g := fun t => ‖boundaryPoint p t‖^2
  have hZ : Continuous (boundaryPoint p) := Stage4.Proofs.Fubini.continuous_mk (boundary_regularity p).1 (boundary_regularity p).2.1
  have hf : Continuous f := (regularisedQ_regular p.time p.wall).2.1.continuous.comp hZ
  have hg : Continuous g := hZ.norm.pow 2
  have ht : (0:ℝ) ≤ p.time := p.time.property
  have hd : 0 < (p.time:ℝ)+2 := by linarith
  have hb (t : ℝ) := regularised_penalty_bound p (boundaryPoint p t) (by rw [(regularisedMeasure_density_support p).2.2.1]; exact (boundary_geometry p).2.2.1.isClosed.frontier_subset (RobinCircle.boundary_mem p t))
  change 0 ≤ circularMean f - circularMean g ∧ _
  rw [← BoundaryMean.mean_sub hf hg]
  refine ⟨(mean_const 0) ▸ mean_mono continuous_const (hf.sub hg) (fun t => (hb t).1),?_⟩
  have h := mean_mono (hf.sub hg) (continuous_const (y := 16*p.radius^2/((p.time:ℝ)+2))) (fun t => (hb t).2.trans ?_)
  · rwa [mean_const] at h
  · field_simp [hd.ne']; nlinarith [sq_nonneg p.radius]

theorem modifiedRobin_mixed (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple)
    (newton : NewtonianDensityPrinciple)
    (a : ℝ) (ha : a ∈ Ioo (-1 : ℝ) (Real.sqrt 2)) :
    ∃ q : QParam, qWall q = a ∧ ∀ ℓ : ℝ, IsHardRobin q ℓ ↔
      ℓ = 1 - 2 * Real.log (qRadius q) + 2 * a * (a - qRadius q * (q : ℝ)) := by
  obtain ⟨q,_,haq⟩ := qWall_strictMono_bijOn.2.surjOn ha
  subst a
  letI := Path.fixedWallFilter_neBot q
  obtain ⟨ℓ,hℓ,hlim,hu⟩ := hardEulerLagrange_robin_limit ap kernel weyl removal newton q
  have hnorm := (((((tendsto_const_nhds (x := 2/Real.pi)).mul (square_limit q)).sub
    ((ParamLimit.constantTerm q).pow 2)).add_const 2).sub ((tendsto_const_nhds (x := (2:ℝ))).mul ((Geometry.radius_tendsto q).pow 2)))
  let e := fun p : MixedWall => circularMean (fun t => regularisedQ p.time p.wall (boundaryPoint p t)) -
    circularMean (fun t => ‖boundaryPoint p t‖^2)
  have hpen : Tendsto e (fixedWallFilter q) (𝓝 0) := by
    have hd : Tendsto (fun p : MixedWall => (p.time:ℝ)+2) (fixedWallFilter q) atTop :=
      tendsto_atTop_mono (fun p => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)) (RobinLimit.timeReal q)
    have up := ((tendsto_const_nhds (x := (16:ℝ))).mul ((Geometry.radius_tendsto q).pow 2)).div_atTop hd
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up (fun p => (mean_penalty p).1) (fun p => (mean_penalty p).2)
  have hR := (Real.continuousAt_log (ConstrainedGinibre.Proofs.Coordinates.qRadius_pos q).ne').tendsto.comp (Geometry.radius_tendsto q)
  have h := (((tendsto_const_nhds (x := (-2:ℝ))).mul hR).add hnorm).add hpen
  have he := h.congr (f₂ := regularisedRobin) fun p => by
    rw [RobinMean.regularisedRobin_boundary_mean ap kernel weyl removal newton p]
    change -2*Real.log p.radius+_+e p = _
    dsimp only [e]
    rw [boundaryPoint_norm_sq_mean]
    ring
  have hvalue := tendsto_nhds_unique hlim he
  rw [hard_boundary_square_mean] at hvalue
  have hfinal : ℓ = 1-2*Real.log (qRadius q)+2*qWall q*(qWall q-qRadius q*(q:ℝ)) := by linarith
  exact ⟨q,rfl,fun c => ⟨fun hc => (hu c hc).trans hfinal, fun hc => (hc.trans hfinal.symm) ▸ hℓ⟩⟩

end ConstrainedGinibre.Stage5.Proofs.Modified
end
