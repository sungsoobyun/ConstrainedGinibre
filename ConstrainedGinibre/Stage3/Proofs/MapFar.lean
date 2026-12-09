module

public import ConstrainedGinibre.Stage3.Definitions
public import ConstrainedGinibre.Stage3.Proofs.Gluing
public import ConstrainedGinibre.Stage2.Proofs.Growth
public import Mathlib.Tactic

open ConstrainedGinibre.Conditional

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage3.Proofs.MapFar

open Stage2.Proofs.Growth Gluing

theorem pullback_bound (p : MixedWall) (w : openExterior) {C : ℝ} (hC : 0 ≤ C)
    (hg : ‖exteriorMap p w - (p.radius:ℂ)*(w:ℂ)‖ ≤ C) :
    ‖exteriorMap p w‖ ≤ (p.radius+C)*‖(w:ℂ)‖ := by
  have h := norm_add_le (exteriorMap p w - (p.radius:ℂ)*(w:ℂ)) ((p.radius:ℂ)*(w:ℂ))
  rw [sub_add_cancel,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Basic.radius_pos p)] at h
  have hw : 1 ≤ ‖(w:ℂ)‖ := (show 1 < ‖(w:ℂ)‖ from w.property).le
  nlinarith [mul_nonneg hC (sub_nonneg.mpr hw)]

theorem approx (p : MixedWall) : ∃ K > (0:ℝ), ∃ T > (0:ℝ), ∀ w : openExterior, T < ‖(w:ℂ)‖ →
    ‖exteriorCauchyValue p w (exteriorMap p w) - ((p.radius:ℂ)*(w:ℂ))⁻¹‖ ≤ K/‖(w:ℂ)‖^2 := by
  obtain ⟨C,hC,h⟩ := Asymptotics.isBigO_iff'.mp (exteriorMap_laurent p)
  obtain ⟨S,hS,hsub⟩ := mem_cocompact.mp h
  obtain ⟨T,hT,hb⟩ := hS.isBounded.exists_pos_norm_le
  let b : ℂ := ((2*p.strength*p.radius*Real.sin p.angle^3/(3*Real.pi):ℝ):ℂ)
  refine ⟨C+‖b‖,by positivity,T,hT,fun w hw => ?_⟩
  have ht := hsub (show (w:ℂ) ∈ Sᶜ from fun hx => hw.not_ge (hb _ hx))
  let z := exteriorMap p w
  let u := (w:ℂ)
  let r := (p.radius:ℂ)
  let c := (p.constantTerm:ℂ)
  let err := z - (r*u+c+(r-r⁻¹)/u+b/u^2)
  have hE : ‖err‖ ≤ C * (‖u‖^3)⁻¹ := by
    simpa only [Set.mem_setOf_eq,err,z,r,c,u,b,exteriorMap,exteriorSchwarz,norm_inv,norm_pow,Complex.ofReal_sub,Complex.ofReal_inv] using ht
  have hu : 1 < ‖u‖ := w.property
  have hun : u ≠ 0 := norm_pos_iff.mp (by linarith)
  have hrn : r ≠ 0 := Complex.ofReal_ne_zero.mpr (Basic.radius_pos p).ne'
  have alg : exteriorCauchyValue p w z - (r*u)⁻¹ = -(err+b/u^2) := by
    change c+r*(u+u⁻¹)-z-(r*u)⁻¹ = _
    dsimp only [err]
    field_simp
    <;> ring
  rw [alg, norm_neg]
  apply (norm_add_le _ _).trans
  rw [norm_div,norm_pow]
  have hpos : 0 < ‖u‖ := by linarith
  calc
    _ ≤ C / ‖u‖^3 + ‖b‖/‖u‖^2 := by gcongr; exact hE
    _ ≤ C / ‖u‖^2 + ‖b‖/‖u‖^2 := by
      gcongr <;> first | exact hu.le | norm_num
    _ = _ := by ring


theorem piecewiseCauchy_asymptotic (ap : AnnularArgumentPrinciple) (p : MixedWall) :
    (fun z : ℂ => piecewiseCauchy ap p z - z⁻¹) =O[cocompact ℂ] (fun z : ℂ => (z ^ 2)⁻¹) := by
  obtain ⟨K,hK,T,hT,ha⟩ := approx p
  obtain ⟨C,hC,hg⟩ := Stage2.Proofs.Growth.bound p
  let D := p.radius + C
  have hR := Basic.radius_pos p
  have hD : 0 < D := by dsimp [D]; linarith
  apply Asymptotics.IsBigO.of_bound (K*D^2+C*D/p.radius)
  filter_upwards [(boundary_geometry p).2.2.1.compl_mem_cocompact,
    tendsto_norm_cocompact_atTop (Ioi_mem_atTop (D*T))] with z hz hn
  change D*T < ‖z‖ at hn
  obtain ⟨w,rfl,_⟩ := (exteriorMap_preimages ap p z).1 hz
  let z := exteriorMap p w
  let u := (w:ℂ)
  let r := (p.radius:ℂ)
  have hd : ‖z‖ ≤ D*‖u‖ := pullback_bound p w hC (hg w)
  have hw : T < ‖u‖ := by by_contra! h; exact hn.not_ge (hd.trans (mul_le_mul_of_nonneg_left h hD.le))
  have hu : 0 < ‖u‖ := hT.trans hw
  have hz' : 0 < ‖z‖ := (mul_pos hD hT).trans hn
  have hr : ‖r‖ = p.radius := by simp [r, abs_of_pos hR]
  have hrec : ‖(r*u)⁻¹-z⁻¹‖ ≤ C/(p.radius*‖u‖*‖z‖) := by
    rw [show (r*u)⁻¹-z⁻¹ = (z-r*u)/((r*u)*z) by
      field_simp [(norm_pos_iff.mp hu), (norm_pos_iff.mp hz'), show r ≠ 0 by simpa [r] using hR.ne']
      <;> ring, norm_div,norm_mul,norm_mul,hr]
    gcongr
    exact hg w
  rw [outside_value ap, norm_inv,norm_pow]
  change ‖exteriorCauchyValue p w z - z⁻¹‖ ≤ (K*D^2+C*D/p.radius)*(‖z‖^2)⁻¹
  have h := norm_add_le (exteriorCauchyValue p w z-(r*u)⁻¹) ((r*u)⁻¹-z⁻¹)
  rw [sub_add_sub_cancel] at h
  apply h.trans
  calc
    _ ≤ K/‖u‖^2 + C/(p.radius*‖u‖*‖z‖) := add_le_add (ha w hw) hrec
    _ ≤ K*D^2/‖z‖^2 + (C*D/p.radius)/‖z‖^2 := by
      apply add_le_add
      · apply (div_le_div_iff₀ (sq_pos_of_pos hu) (sq_pos_of_pos hz')).mpr
        nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz'.le hd 2) hK.le]
      · field_simp [hR.ne',hu.ne',hz'.ne']
        <;> first | positivity | nlinarith [mul_le_mul_of_nonneg_left hd hC]
    _ = _ := by ring

end ConstrainedGinibre.Stage3.Proofs.MapFar
end
