module
public import ConstrainedGinibre.ProofInputs.EllipseMapD
public import ConstrainedGinibre.ProofInputs.WeylC
public import ConstrainedGinibre.Stage3.Proofs.Identification
public import ConstrainedGinibre.Stage3.Proofs.Laplacian
@[expose] public noncomputable section
open Complex Set Filter Metric MeasureTheory ConstrainedGinibre
open scoped NNReal Topology ComplexConjugate
namespace Stage10D

abbrev mid (A B : ℝ) := (A+B)/2
abbrev dif (A B : ℝ) := (A-B)/2
abbrev cap (A B : ℝ) := (2*A*B)/(A+B)

theorem axes_gap {A B : ℝ} (ha : 0 < A) (hb : 0 < B) : |dif A B| < mid A B := by
  apply abs_lt.mpr; dsimp [dif,mid]; constructor <;> linarith

theorem T_disk {A B : ℝ} {w : ℂ} (hw : ‖w‖ ≤ 1) :
    T (mid A B) (dif A B) w = Stage8.Proofs.Area.chart 0 A B w := by
  apply Complex.ext <;> simp [T,fold,hw,Stage8.Proofs.Area.chart,mid,dif] <;> ring

theorem coord_disk {A B : ℝ} (ha : 0 < A) (hb : 0 < B) (z : ℂ) :
    z ∈ closedAxisEllipse 0 A B ↔ ‖coord _ _ (axes_gap ha hb) z‖ ≤ 1 := by
  constructor
  · intro hz
    rw [← Stage8.Proofs.Area.chart_image 0 ha hb] at hz
    obtain ⟨w,hw,rfl⟩ := hz
    have h : ‖w‖ ≤ 1 := by simpa using hw
    rw [← T_disk h, coord_T]
    exact h
  · intro h
    rw [← Stage8.Proofs.Area.chart_image 0 ha hb]
    exact ⟨_,by simpa using h,(T_disk h).symm.trans (T_coord _ _)⟩

theorem coord_diff {a b : ℝ} (h : |b| < a) (z : ℂ) (hz : 1 < ‖coord a b h z‖) :
    DifferentiableAt ℂ (coord a b h) z := by
  let w := coord a b h z
  have hw : 1 < ‖w‖ := hz
  have hn : w ≠ 0 := norm_pos_iff.mp (by linarith)
  have hd : HasDerivAt (fun y : ℂ => (a:ℂ)*y+(b:ℂ)*y⁻¹) ((a:ℂ)+(b:ℂ)*(-(w^2)⁻¹)) w := by
    simpa [div_eq_mul_inv,Pi.add_def] using ((hasDerivAt_id w).const_mul (a:ℂ)).add (((hasDerivAt_id w).inv hn).const_mul (b:ℂ))
  have ha := (abs_nonneg b).trans_lt h
  have hne : (a:ℂ)+(b:ℂ)*(-(w^2)⁻¹) ≠ 0 := by
    intro e
    have en := congrArg norm (show (a:ℂ) = (b:ℂ)*(w^2)⁻¹ by linear_combination e)
    simp only [norm_mul,norm_inv,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha] at en
    have hs : (‖w‖^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left hs (abs_nonneg b)]
  apply (hd.of_local_left_inverse (coord_lip h).continuous.continuousAt hne ?_).differentiableAt
  filter_upwards [(isOpen_lt continuous_const (coord_lip h).continuous.norm).mem_nhds hz] with y hy
  simpa [T,fold,not_le.mpr hy] using T_coord h y

def candidate (A B : ℝ) (ha : 0 < A) (hb : 0 < B) (z : ℂ) :=
  (cap A B : ℂ)*fold (coord _ _ (axes_gap ha hb) z)

theorem candidate_lip {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    ∃ L, LipschitzWith L (candidate A B ha hb) := by
  exact ⟨_,((ContinuousLinearMap.mul ℝ ℂ (cap A B : ℂ)).lipschitzWith.comp (fold_lip.comp (coord_lip (axes_gap ha hb))))⟩

theorem candidate_inside {A B : ℝ} (ha : 0 < A) (hb : 0 < B) {z : ℂ} (hz : z ∈ closedAxisEllipse 0 A B) :
    candidate A B ha hb z = star z - (((A-B)/(A+B) : ℝ):ℂ)*z := by
  let w := coord _ _ (axes_gap ha hb) z
  have hw : ‖w‖ ≤ 1 := (coord_disk ha hb _).mp hz
  have e : z = (mid A B:ℂ)*w+(dif A B:ℂ)*conj w := by
    simpa [T,fold,hw,w] using (T_coord (axes_gap ha hb) z).symm
  change (cap A B:ℂ)*fold w = conj z - _*z
  rw [fold,if_pos hw,e]
  simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_conj,cap,mid,dif]
  push_cast
  have h : (A:ℂ)+B ≠ 0 := by exact_mod_cast (add_pos ha hb).ne'
  field_simp [h]; ring

theorem candidate_outside {A B : ℝ} (ha : 0 < A) (hb : 0 < B) {z : ℂ} (hz : z ∉ closedAxisEllipse 0 A B) :
    DifferentiableAt ℂ (candidate A B ha hb) z := by
  have hw := lt_of_not_ge fun e => hz ((coord_disk ha hb _).mpr e)
  have h := axes_gap ha hb
  have he := (isOpen_lt continuous_const (coord_lip h).continuous.norm).mem_nhds hw
  apply ((coord_diff h z hw).inv (norm_pos_iff.mp (by linarith))).const_mul (cap A B : ℂ) |>.congr_of_eventuallyEq
  filter_upwards [he] with y hy
  simp [candidate,fold,not_le.mpr hy]

theorem seam_null {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    ∀ᵐ z ∂normalisedArea, ‖coord _ _ (axes_gap ha hb) z‖ ≠ 1 := by
  let S := {z : ℂ | ‖coord _ _ (axes_gap ha hb) z‖ = 1}
  have hm : MeasurableSet S := (isClosed_eq (coord_lip (axes_gap ha hb)).continuous.norm continuous_const).measurableSet
  let chart := Stage8.Proofs.Area.chart 0 A B
  have hinj : Function.Injective chart := by
    intro x y he
    have hre := congrArg Complex.re he
    have him := congrArg Complex.im he
    simp [chart,Stage8.Proofs.Area.chart] at hre him
    exact Complex.ext (hre.resolve_right ha.ne') (him.resolve_right hb.ne')
  have sub : chart ⁻¹' S ⊆ sphere (0:ℂ) 1 := by
    intro w hw
    change ‖coord _ _ (axes_gap ha hb) (chart w)‖ = 1 at hw
    have he := (T_disk hw.le).symm.trans (T_coord (axes_gap ha hb) (chart w))
    have h := hinj he
    rw [h] at hw
    simpa only [mem_sphere,dist_zero_right] using hw
  have hv := measure_mono_null sub (volume.addHaar_sphere (0:ℂ) 1)
  rw [← Measure.map_apply (Stage8.Proofs.Area.chart_cont 0 A B).measurable hm] at hv
  rw [show Measure.map chart volume = _ from Stage8.Proofs.Area.chart_volume 0 ha hb, smul_apply, smul_eq_mul] at hv
  have h0 := (mul_eq_zero.mp hv).resolve_left (by positivity)
  rw [ae_iff]
  simpa [S,normalisedArea, smul_apply] using (show normalisedArea S = 0 by simp [normalisedArea,smul_apply,h0])

end Stage10D
end
