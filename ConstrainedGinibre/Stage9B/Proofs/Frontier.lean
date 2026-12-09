module

public import ConstrainedGinibre.Stage9
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage5.Proofs.Geometry
public import ConstrainedGinibre.Stage7.Proofs.Geometry
public import ConstrainedGinibre.Stage9.Proofs.Profiles

/-! Stage 9B. Frontier. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre.Stage9B.Proofs.Frontier

open Stage7.Proofs.Geometry
open ConstrainedGinibre.Proofs.Coordinates (qRadius_pos)

theorem height_pos (q : QParam) {u : ℝ} (hu : u ∈ Ioo (q:ℝ) 1) : 0 < hardHeight q u := by
  haveI : (fixedWallFilter q).NeBot := fixedWallFilter_neBot q
  have hθ : Real.arccos u ∈ Ioo 0 Real.pi :=
    ⟨Real.arccos_pos.mpr hu.2,Real.arccos_lt_pi.mpr (q.property.1.trans hu.1)⟩
  apply (mul_pos (qRadius_pos q) (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)).trans_le
  exact le_of_tendsto_of_tendsto ((Stage5.Proofs.Geometry.radius_tendsto q).mul_const _)
    (Stage5.Proofs.Geometry.coords q u ⟨(q.property.1.trans hu.1).le,hu.2.le⟩).2
    (.of_forall fun p => ((boundary_shape p).2 _ hθ).2)

theorem arc_closed (q : QParam) (σ : ℝ) (hs : σ = 1 ∨ σ = -1) {u : ℝ} (hu : u ∈ Icc (q:ℝ) 1) :
    Complex.mk (qWall q + qRadius q*(u-(q:ℝ))) (σ*hardHeight q u) ∈ frontier (hardBulk q) := by
  let f := fun x : ℝ => Complex.mk (qWall q+qRadius q*(x-(q:ℝ))) (σ*hardHeight q x)
  have hf : Continuous f := Stage4.Proofs.Fubini.continuous_mk (by fun_prop) (continuous_const.mul (Stage4.Proofs.Levels.height_cont q))
  have hi : Ioo (q:ℝ) 1 ⊆ f ⁻¹' frontier (hardBulk q) := by
    intro x hx
    let h := qRadius q*(x-(q:ℝ))
    have hR := qRadius_pos q
    have he : (q:ℝ)+h/qRadius q = x := by dsimp [h]; field_simp; ring
    have hd : H q h = hardHeight q x := by rw [H,he]
    have ht := arc_frontier q (mul_pos hR (sub_pos.mpr hx.1))
      (mul_lt_mul_of_pos_left (sub_lt_sub_right hx.2 _) hR) (hd ▸ height_pos q hx) hs
    change Complex.mk _ (σ*H q h) ∈ _ at ht
    simpa only [f,Set.mem_preimage,hd] using! ht
  have ht := closure_minimal hi (isClosed_frontier.preimage hf)
  rw [closure_Ioo q.property.2.ne] at ht
  exact ht hu

theorem hard_bulk_frontier (q : QParam) :
    let Γ := (fun u : ℝ =>
      Complex.mk (qWall q + qRadius q * (u - (q : ℝ))) (hardHeight q u)) '' Icc (q : ℝ) 1
    frontier (hardBulk q) =
      {z : ℂ | z.re = qWall q ∧ |z.im| ≤ contactHeight q} ∪
        Γ ∪ (fun z : ℂ => star z) '' Γ := by
  dsimp only
  let a := qWall q
  let R := qRadius q
  let W := R*(1-(q:ℝ))
  let f := fun u : ℝ => Complex.mk (a+R*(u-(q:ℝ))) (hardHeight q u)
  have hR : 0 < R := qRadius_pos q
  have hW : 0 < W := width_pos q
  have hc : IsClosed {z : ℂ | a ≤ z.re ∧ z.re ≤ a+W ∧ |z.im| ≤ H q (z.re-a)} :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        (isClosed_le Complex.continuous_im.abs ((H_cont q).comp (Complex.continuous_re.sub continuous_const))))
  have hK := closure_minimal (s := hardBulk q) (t := {z : ℂ | a ≤ z.re ∧ z.re ≤ a+W ∧ |z.im| ≤ H q (z.re-a)})
    (fun _ hz => ⟨hz.1.le,hz.2.1.le,hz.2.2.le⟩) hc
  ext z
  constructor
  · intro hz
    rw [frontier,(hardBulk_slice q).1.interior_eq] at hz
    obtain ⟨hx,hr,hy⟩ := hK hz.1
    by_cases he : z.re = a
    · left; left
      exact ⟨he,by simpa [he,H_zero] using hy⟩
    have hx' : a < z.re := lt_of_le_of_ne hx (Ne.symm he)
    let u := (q:ℝ)+(z.re-a)/R
    have hu : u ∈ Icc (q:ℝ) 1 := by
      refine ⟨le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hx) hR.le),?_⟩
      dsimp [u]; apply (le_sub_iff_add_le').mp
      exact (div_le_iff₀ hR).mpr (by dsimp [W] at hr; linarith only [hr,mul_comm R (1-(q:ℝ))])
    have hxy : a+R*(u-(q:ℝ)) = z.re := by dsimp [u]; field_simp; ring
    have hEq : |z.im| = hardHeight q u := by
      apply le_antisymm hy
      by_contra! h
      by_cases ht : z.re < a+W
      · exact hz.2 ⟨hx',ht,h⟩
      · have hr' := le_antisymm hr (le_of_not_gt ht)
        have hu' : u = 1 := by dsimp [u]; rw [hr']; dsimp [W]; field_simp; ring
        change |z.im| < hardHeight q u at h
        rw [hu',Stage9.Proofs.Profiles.height_one] at h
        exact (abs_nonneg _).not_gt h
    by_cases hp : 0 ≤ z.im
    · left; right
      exact ⟨u,hu,Complex.ext hxy (by simpa [abs_of_nonneg hp] using hEq.symm)⟩
    · right
      refine ⟨f u,⟨u,hu,rfl⟩,Complex.ext ?_ ?_⟩
      · exact hxy
      · change -(hardHeight q u) = z.im
        rw [← hEq,abs_of_neg (lt_of_not_ge hp),neg_neg]
  · rintro ((⟨hx,hy⟩ | ⟨u,hu,rfl⟩) | ⟨_,⟨u,hu,rfl⟩,rfl⟩)
    · have hf := Stage4.Proofs.Fubini.continuous_mk (continuous_const (y:=a)) continuous_id
      have hi : Ioo (-(contactHeight q)) (contactHeight q) ⊆ (Complex.mk a) ⁻¹' frontier (hardBulk q) :=
        fun _ h => wall_frontier q (abs_lt.mpr h)
      have h := closure_minimal hi (isClosed_frontier.preimage hf)
      rw [closure_Ioo (by linarith [(height_endpoints_contact q).2.2] : -(contactHeight q) ≠ contactHeight q)] at h
      have he : Complex.mk a z.im = z := Complex.ext hx.symm rfl
      exact he ▸ h (abs_le.mp hy)
    · simpa [freeBoundaryArc] using arc_closed q 1 (Or.inl rfl) hu
    · convert arc_closed q (-1) (Or.inr rfl) hu using 1 <;> simp [freeBoundaryArc,Complex.ext_iff]

end ConstrainedGinibre.Stage9B.Proofs.Frontier
end
