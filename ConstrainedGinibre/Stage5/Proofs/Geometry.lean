module

public import ConstrainedGinibre.Stage5.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage5.Proofs.Path
public import ConstrainedGinibre.Stage4.Proofs.WeakLimit

/-! Stage 5. Geometry. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage5.Proofs.Geometry

open Stage4.Proofs.WeakLimit

theorem atWall_eq (q : QParam) (p : MixedWall) (h : (p.wall : ℝ) = qWall q) :
    ∃ hm : qWall q ∈ mixedWalls (regStrength p.time), atWall q p.time hm = p := by
  rcases p with ⟨t,⟨b,hb⟩⟩
  change b = qWall q at h
  subst b
  exact ⟨hb,rfl⟩

theorem coords (q : QParam) (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) :
    Tendsto (fun p => boundaryX p (Real.arccos u)) (fixedWallFilter q) (𝓝 (hardSliceX q u)) ∧
    Tendsto (fun p => boundaryY p (Real.arccos u)) (fixedWallFilter q) (𝓝 (hardHeight q u)) := by
  have h : Tendsto (fun t => coordinates q t u) atTop (𝓝 (hardSliceX q u,hardHeight q u)) :=
    Metric.tendsto_nhds.mpr fun ε hε => (coordinates_close q hε).mono fun t ht => ht u hu
  have h' := h.comp (Path.time_tendsto q)
  have he : (fun p => coordinates q p.time u) =ᶠ[fixedWallFilter q] fun p => (boundaryX p (Real.arccos u),boundaryY p (Real.arccos u)) := by
    filter_upwards [Path.wall_eventually q] with p hp
    obtain ⟨hm,he⟩ := atWall_eq q p hp
    simp [coordinates,hm,he]
  have H : Tendsto (fun p => (boundaryX p (Real.arccos u),boundaryY p (Real.arccos u))) (fixedWallFilter q) (𝓝 (hardSliceX q u,hardHeight q u)) := h'.congr' he
  exact ⟨(continuous_fst.tendsto _).comp H,(continuous_snd.tendsto _).comp H⟩

theorem radius_tendsto (q : QParam) : Tendsto MixedWall.radius (fixedWallFilter q) (𝓝 (qRadius q)) := by
  apply ((radius_limit q).comp (Path.time_tendsto q)).congr'
  filter_upwards [Path.wall_eventually q] with p hp
  obtain ⟨hm,he⟩ := atWall_eq q p hp
  simp [radiusAt,hm,he]

theorem hard_support_approximation (q : QParam) (z : ℂ) (hz : z ∈ (explicitHardMeasure q).support) :
    ∃ x : MixedWall → ℂ, Tendsto x (fixedWallFilter q) (𝓝 z) ∧
      ∀ᶠ p in fixedWallFilter q, x p ∈ (regularisedMeasure p).support := by
  let S := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  let f := fun v : ℝ × ℝ => Complex.mk (hardSliceX q v.1) (v.2 * hardHeight q v.1)
  have hf : Continuous f := Stage4.Proofs.Fubini.continuous_mk ((hardSlice_regular q).2.1.comp continuous_fst)
    (continuous_snd.mul ((hardSlice_regular q).1.comp continuous_fst))
  have hS : IsCompact (f '' S) := (isCompact_Icc.prod isCompact_Icc).image hf
  rw [← sliceLimit_decomposition] at hz
  have hx := Stage4.Proofs.HardSlices.slice_support q measurableSet_Ioo (f '' S) hS.isClosed (by
    rintro ⟨u,y⟩ ⟨hu,hy⟩
    have hY : 0 < hardHeight q u := lt_of_le_of_lt (abs_nonneg y) hy
    refine ⟨(u,y/hardHeight q u),⟨Ioo_subset_Icc_self hu,?_⟩,?_⟩
    · exact abs_le.mp (by rw [abs_div,abs_of_pos hY]; exact (div_le_one hY).mpr hy.le)
    · dsimp [f,Stage4.Proofs.HardSlices.chart]; rw [div_mul_cancel₀ _ hY.ne'])
  obtain ⟨⟨u,k⟩,⟨hu,hk⟩,rfl⟩ := hx hz
  let θ := Real.arccos u
  have hθ : θ ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩
  obtain ⟨hX,hY⟩ := coords q u hu
  refine ⟨fun p => Complex.mk (boundaryX p θ) (k*boundaryY p θ),?_,?_⟩
  · exact (Stage4.Proofs.Fubini.continuous_mk continuous_fst continuous_snd).continuousAt.tendsto.comp
      (hX.prodMk_nhds (tendsto_const_nhds.mul hY))
  · apply Filter.Eventually.of_forall
    intro p
    rw [(regularisedMeasure_density_support p).2.2.1]
    refine ⟨θ,hθ,rfl,?_⟩
    change |k*boundaryY p θ| ≤ boundaryY p θ
    rw [abs_mul,abs_of_nonneg (Stage4.Proofs.HardSlices.y_nonneg p hθ)]
    exact mul_le_of_le_one_left (Stage4.Proofs.HardSlices.y_nonneg p hθ) (abs_le.mpr hk)

end ConstrainedGinibre.Stage5.Proofs.Geometry
end
