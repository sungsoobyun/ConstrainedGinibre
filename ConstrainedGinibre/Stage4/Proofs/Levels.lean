module

public import ConstrainedGinibre.Stage4.Definitions
public import Mathlib.Tactic

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage4.Proofs.Levels

theorem height_cont (q : QParam) : Continuous (hardHeight q) :=
  continuous_IccExtend_iff.mpr (continuous_height q)

theorem peak_value (q : QParam) : hardHeight q (peakPoint q) = peakHeight q := rfl

theorem lower_value (q : QParam) (s : Icc (0 : ℝ) (peakHeight q)) :
    hardHeight q (uMinus q s) = s := (uMinus_spec q s _).2 rfl

theorem upper_value (q : QParam) (s : Icc (contactHeight q) (peakHeight q)) :
    hardHeight q (uPlus q s) = s := (uPlus_spec q s _).2 rfl

theorem increasing (q : QParam) : StrictMonoOn (hardHeight q) (Icc (-1) (peakPoint q : ℝ)) :=
  (height_at_peak q).1

theorem decreasing (q : QParam) : StrictAntiOn (hardHeight q) (Icc (peakPoint q : ℝ) (q : ℝ)) :=
  (height_at_peak q).2.1

theorem section_measurable (q : QParam) (y : ℝ) : MeasurableSet (wallSuperlevel q y) :=
  measurableSet_Ioo.inter (isOpen_lt continuous_const (height_cont q)).measurableSet

theorem lower_lt_peak (q : QParam) (s : Icc (0 : ℝ) (peakHeight q)) (hs : (s : ℝ) < peakHeight q) :
    (uMinus q s : ℝ) < peakPoint q := by
  apply ((increasing q).lt_iff_lt (uMinus q s).property ⟨(peakPoint q).property.1.le, le_rfl⟩).mp
  simpa only [lower_value, peak_value] using hs

theorem peak_lt_upper (q : QParam) (s : Icc (contactHeight q) (peakHeight q)) (hs : (s : ℝ) < peakHeight q) :
    (peakPoint q : ℝ) < uPlus q s := by
  apply ((decreasing q).lt_iff_gt (uPlus q s).property ⟨le_rfl,(peakPoint q).property.2.le⟩).mp
  simpa only [upper_value, peak_value] using hs

theorem wallSuperlevel_low (q : QParam) (y : ℝ) (hc : |y| ≤ contactHeight q) :
    wallSuperlevel q y = Ioo (uMinus q ⟨|y|, abs_nonneg y, hc.trans (height_at_peak q).2.2.1.le⟩ : ℝ) (q : ℝ) := by
  let s : Icc (0 : ℝ) (peakHeight q) := ⟨|y|, abs_nonneg y, hc.trans (height_at_peak q).2.2.1.le⟩
  have hq : hardHeight q (q : ℝ) = contactHeight q := (height_endpoints_contact q).2.1
  ext u
  change (u ∈ Ioo (-1) (q : ℝ) ∧ (s : ℝ) < hardHeight q u) ↔ (uMinus q s : ℝ) < u ∧ u < q
  by_cases hu : u ≤ peakPoint q
  · constructor
    · rintro ⟨⟨hl,hr⟩, h⟩
      exact ⟨((increasing q).lt_iff_lt (uMinus q s).property ⟨hl.le,hu⟩).mp ((lower_value q s).symm ▸ h), hr⟩
    · rintro ⟨hl,hr⟩
      have h₀ := (uMinus q s).property.1.trans_lt hl
      exact ⟨⟨h₀,hr⟩,(lower_value q s) ▸ increasing q (uMinus q s).property ⟨h₀.le,hu⟩ hl⟩
  · have hm := lt_of_not_ge hu
    have hl := (uMinus q s).property.2.trans_lt hm
    constructor
    · exact fun h => ⟨hl,h.1.2⟩
    · rintro ⟨_,hr⟩
      exact ⟨⟨(peakPoint q).property.1.trans hm,hr⟩, hc.trans_lt (hq ▸
        decreasing q ⟨hm.le,hr.le⟩ ⟨(peakPoint q).property.2.le,le_rfl⟩ hr)⟩

theorem wallSuperlevel_middle (q : QParam) (y : ℝ) (hc : contactHeight q < |y|)
    (hb : |y| < peakHeight q) :
    wallSuperlevel q y = Ioo (uMinus q ⟨|y|, abs_nonneg y, hb.le⟩ : ℝ)
      (uPlus q ⟨|y|, hc.le, hb.le⟩ : ℝ) := by
  let s : Icc (0 : ℝ) (peakHeight q) := ⟨|y|,abs_nonneg y,hb.le⟩
  let t : Icc (contactHeight q) (peakHeight q) := ⟨|y|,hc.le,hb.le⟩
  have hL := lower_lt_peak q s hb
  have hU := peak_lt_upper q t hb
  ext u
  change (u ∈ Ioo (-1) (q : ℝ) ∧ (s : ℝ) < hardHeight q u) ↔
    (uMinus q s : ℝ) < u ∧ u < (uPlus q t : ℝ)
  constructor
  · rintro ⟨⟨hl,hr⟩,h⟩
    by_cases hm : u ≤ peakPoint q
    · exact ⟨((increasing q).lt_iff_lt (uMinus q s).property ⟨hl.le,hm⟩).mp ((lower_value q s).symm ▸ h),hm.trans_lt hU⟩
    · exact ⟨hL.trans (lt_of_not_ge hm),((decreasing q).lt_iff_gt (uPlus q t).property
          ⟨le_of_not_ge hm,hr.le⟩).mp (by simpa only [upper_value] using h)⟩
  · rintro ⟨hl,hr⟩
    have h₀ := (uMinus q s).property.1.trans_lt hl
    have h₁ := hr.trans_le (uPlus q t).property.2
    refine ⟨⟨h₀,h₁⟩,?_⟩
    by_cases hm : u ≤ peakPoint q
    · exact (lower_value q s) ▸ increasing q (uMinus q s).property ⟨h₀.le,hm⟩ hl
    · exact (upper_value q t) ▸ decreasing q ⟨le_of_not_ge hm,h₁.le⟩ (uPlus q t).property hr

theorem wallSuperlevel_high (q : QParam) (y : ℝ) (hb : peakHeight q ≤ |y|) :
    wallSuperlevel q y = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro u ⟨hu,hy⟩
  by_cases hm : u = (peakPoint q : ℝ)
  · exact (not_lt_of_ge hb) (by simpa only [hm, peak_value] using hy)
  · exact (not_lt_of_ge hb) (hy.trans ((height_at_peak q).2.2.2 u ⟨hu.1.le,hu.2.le⟩ hm))

theorem wallDensity_sections (q : QParam) (y : ℝ) :
    MeasurableSet (wallSuperlevel q y) ∧
    wallDensity q y = qRadius q / Real.pi * (volume (wallSuperlevel q y)).toReal := by
  refine ⟨section_measurable q y, ?_⟩
  by_cases hb : |y| ≤ peakHeight q
  · by_cases hc : |y| ≤ contactHeight q
    · rw [wallSuperlevel_low q y hc, Real.volume_Ioo, ENNReal.toReal_ofReal]
      · simp [wallDensity,hb,hc]
      · exact sub_nonneg.mpr ((uMinus q _).property.2.trans (peakPoint q).property.2.le)
    · obtain hlt | heq := lt_or_eq_of_le hb
      · rw [wallSuperlevel_middle q y (lt_of_not_ge hc) hlt, Real.volume_Ioo, ENNReal.toReal_ofReal]
        · simp [wallDensity,hb,hc]
        · exact sub_nonneg.mpr ((uMinus q _).property.2.trans (uPlus q _).property.1)
      · rw [wallSuperlevel_high q y heq.ge]
        have hlo : (uMinus q ⟨|y|,abs_nonneg y,hb⟩ : ℝ) = peakPoint q := by
          apply (increasing q).injOn (uMinus q _).property ⟨(peakPoint q).property.1.le,le_rfl⟩
          rw [lower_value,peak_value]; exact heq
        have hup : (uPlus q ⟨|y|,le_of_not_ge hc,hb⟩ : ℝ) = peakPoint q := by
          apply (decreasing q).injOn (uPlus q _).property ⟨le_rfl,(peakPoint q).property.2.le⟩
          rw [upper_value,peak_value]; exact heq
        simp [wallDensity,hb,hc,hlo,hup]
  · rw [wallSuperlevel_high q y (le_of_not_ge hb)]
    simp [wallDensity,hb]

theorem wallDensity_endpoints (q : QParam) :
    wallDensity q 0 = qRadius q / Real.pi * ((q : ℝ) + 1) ∧
    (∀ y : ℝ, |y| = contactHeight q →
      wallDensity q y = qRadius q / Real.pi *
        ((q : ℝ) - (uMinus q ⟨contactHeight q, (height_endpoints_contact q).2.2.le,
          (height_at_peak q).2.2.1.le⟩ : ℝ))) ∧
    ∀ y : ℝ, peakHeight q ≤ |y| → wallDensity q y = 0 := by
  have hc := (height_endpoints_contact q).2.2
  have hb := (height_at_peak q).2.2.1
  refine ⟨?_,?_,?_⟩
  · let s : Icc (0:ℝ) (peakHeight q) := ⟨0,le_rfl,(hc.trans hb).le⟩
    have hl : (uMinus q s : ℝ) = -1 := by
      apply (increasing q).injOn (uMinus q s).property ⟨le_rfl,(peakPoint q).property.1.le⟩
      exact (lower_value q s).trans (height_endpoints_contact q).1.symm
    simp only [wallDensity, abs_zero, dite_eq_left (hc.trans hb).le, dite_eq_left hc.le]
    change qRadius q / Real.pi * ((q:ℝ) - (uMinus q s : ℝ)) = _
    rw [hl]; ring
  · intro y hy
    simp [wallDensity,hy,hb.le]
  · intro y hy
    rw [(wallDensity_sections q y).2,wallSuperlevel_high q y hy]
    simp

theorem wallDensity_regular (q : QParam) :
    Measurable (wallDensity q) ∧ (∀ y, 0 ≤ wallDensity q y) ∧
    (∀ y, 0 < wallDensity q y ↔ |y| < peakHeight q) ∧ Integrable (wallDensity q) := by
  let S : Set (ℝ × ℝ) := {v | v.1 ∈ Ioo (-1 : ℝ) (q : ℝ) ∧ |v.2| < hardHeight q v.1}
  have hS : MeasurableSet S := (measurable_fst measurableSet_Ioo).inter
    (measurableSet_lt (continuous_abs.comp continuous_snd).measurable ((height_cont q).measurable.comp measurable_fst))
  have hM : Measurable (wallDensity q) := by
    have h := (measurable_measure_prodMk_right (μ := (volume : Measure ℝ)) hS).ennreal_toReal
    have he : wallDensity q = (fun y : ℝ => qRadius q / Real.pi * (volume ((fun x : ℝ => (x,y)) ⁻¹' S)).toReal) := funext fun y => (wallDensity_sections q y).2
    rw [he]; exact measurable_const.mul h
  have hR := div_pos (ConstrainedGinibre.Proofs.Coordinates.qRadius_pos q) Real.pi_pos
  have hN (y : ℝ) : 0 ≤ wallDensity q y := by rw [(wallDensity_sections q y).2]; positivity
  refine ⟨hM,hN,?_,?_⟩
  · intro y
    constructor
    · contrapose!
      exact fun h => ((wallDensity_endpoints q).2.2 y h).le
    · intro hy
      rw [(wallDensity_sections q y).2]
      apply mul_pos hR
      by_cases hc : |y| ≤ contactHeight q
      · rw [wallSuperlevel_low q y hc, Real.volume_Ioo]
        apply (ENNReal.toReal_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr ?_, ENNReal.ofReal_lt_top⟩)
        exact (sub_pos.mpr ((uMinus q _).property.2.trans_lt (peakPoint q).property.2))
      · rw [wallSuperlevel_middle q y (lt_of_not_ge hc) hy, Real.volume_Ioo]
        apply (ENNReal.toReal_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr ?_, ENNReal.ofReal_lt_top⟩)
        exact (sub_pos.mpr ((lower_lt_peak q _ hy).trans (peak_lt_upper q _ hy)))
  · let b := peakHeight q
    let C := qRadius q / Real.pi * ((q : ℝ) + 1)
    have hi : Integrable ((Icc (-b) b).indicator (fun _ : ℝ => C)) volume :=
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator measurableSet_Icc
    apply hi.mono' hM.aestronglyMeasurable
    apply ae_of_all
    intro y
    rw [Real.norm_eq_abs,abs_of_nonneg (hN y)]
    by_cases hy : y ∈ Icc (-b) b
    · rw [indicator_of_mem hy,(wallDensity_sections q y).2]
      apply mul_le_mul_of_nonneg_left _ hR.le
      have hs : wallSuperlevel q y ⊆ Ioo (-1) (q : ℝ) := fun _ h => h.1
      have he := ENNReal.toReal_mono (measure_Ioo_lt_top.ne) (measure_mono (μ := (volume : Measure ℝ)) hs)
      rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [q.property.1] : 0 ≤ (q:ℝ) - -1)] at he
      simpa using he
    · rw [indicator_of_notMem hy, (wallDensity_endpoints q).2.2 y (le_of_lt (lt_of_not_ge
          (fun h => hy (abs_le.mp h))))]


end ConstrainedGinibre.Stage4.Proofs.Levels
end
