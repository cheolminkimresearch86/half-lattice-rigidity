module

public import Work2.W8RadialCells
public import Work2.W8QuantWindows
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-! Sharp integral comparison for the normalized sinc-power window and the
resulting polynomial tails.  The window itself need not be monotone. -/
open MeasureTheory Set
noncomputable section
namespace Work2.QuantWindows
open Cutoffs

def majorant (a x : ℝ) := (max 1 (|x|/a))⁻¹^8

theorem majorant_nonneg (a x : ℝ) : 0 ≤ majorant a x := by unfold majorant; positivity

theorem majorant_even (a x : ℝ) : majorant a (-x)=majorant a x := by simp [majorant]

theorem majorant_antitone {a : ℝ} (ha : 0<a) : AntitoneOn (majorant a) (Ici 0) := by
  intro x hx y hy hxy
  simp only [majorant,abs_of_nonneg (show 0≤x from hx),abs_of_nonneg (show 0≤y from hy)]
  have h₁ : 0<max 1 (x/a) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ h₁ (max_le_max_left _ (div_le_div_of_nonneg_right hxy ha.le))) _

theorem v_le_majorant (s : ℝ) : v s ≤ majorant 6 s := by
  apply (v_le_numerator s).trans
  rw [numerator,←Even.pow_abs (by decide : Even 8),majorant]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rcases le_total (|s|/6) 1 with h|h
  · simpa only [max_eq_left h,inv_one] using! abs_sineKernel_le_one (s/16)
  · have hpos : 0 < |s|/6 := lt_of_lt_of_le zero_lt_one h
    rw [max_eq_right h,←one_div,le_div_iff₀ hpos]
    have hh := abs_sineKernel_mul_argument_le (s/16)
    rw [abs_mul,abs_of_pos Real.pi_pos,abs_div,abs_of_pos (by norm_num : (0:ℝ)<16)] at hh
    nlinarith only [hh,mul_nonneg (show 0≤Real.pi-8/3 by linarith [Real.pi_gt_three])
      (mul_nonneg (abs_nonneg (sineKernel (s/16))) (abs_nonneg s))]

theorem majorant_scale {L : ℝ} (hL : 0<L) (x : ℝ) : majorant 6 (x/L)=majorant (6*L) x := by
  simp only [majorant,abs_div,abs_of_pos hL,div_div, mul_comm L]

theorem majorant_tail_eq {a x : ℝ} (ha : 0<a) (hx : a≤x) : majorant a x = a^8*x^(-8:ℝ) := by
  have hx' := lt_of_lt_of_le ha hx
  rw [majorant,abs_of_pos hx',max_eq_right ((one_le_div ha).mpr hx),Real.rpow_neg hx'.le,
    show (8:ℝ)=((8:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  field_simp

theorem majorant_ray {a b : ℝ} (ha : 0<a) (hb : a≤b) :
    (∫ x in Ioi b, majorant a x)=a^8/(7*b^7) := by
  have hp := lt_of_lt_of_le ha hb
  calc
    _ = ∫ x in Ioi b, a^8*x^(-8:ℝ) := setIntegral_congr_fun measurableSet_Ioi (fun x hx => majorant_tail_eq ha (hb.trans (le_of_lt hx)))
    _ = _ := by
      rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) hp,show (-8:ℝ)+1= -7 by norm_num,Real.rpow_neg hp.le,
        show (7:ℝ)=((7:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      field_simp <;> ring

theorem majorant_half {a : ℝ} (ha : 0<a) : (∫ x in Ioi 0, majorant a x)=8*a/7 := by
  have hA : (∫ x in Ioc 0 a, majorant a x) = a := by
    calc
      _ = ∫ _ in Ioc 0 a, (1:ℝ) := setIntegral_congr_fun measurableSet_Ioc (fun x hx => by
        simp [majorant,abs_of_nonneg hx.1.le,max_eq_left ((div_le_one ha).2 hx.2)])
      _ = _ := by simp [measureReal_def,Real.volume_Ioc,ENNReal.toReal_ofReal ha.le]
  have iA : IntegrableOn (majorant a) (Ioc 0 a) := by
    by_contra hn; rw [integral_undef hn] at hA; linarith
  have iB : IntegrableOn (majorant a) (Ioi a) := by
    by_contra hn
    have h := majorant_ray ha le_rfl
    rw [integral_undef hn] at h
    exact (ne_of_gt (by positivity : 0<a^8/(7*a^7))) h.symm
  rw [←Ioc_union_Ioi_eq_Ioi ha.le,setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi iA iB,hA,majorant_ray ha le_rfl]
  field_simp
  ring

theorem majorant_half_integrable {a : ℝ} (ha : 0<a) : IntegrableOn (majorant a) (Ioi 0) := by
  by_contra hn
  have h := majorant_half ha
  rw [integral_undef hn] at h; linarith

theorem v_cell_sums {L : ℝ} (hL : 1≤L) :
    ∃ B : ℤ → ℝ, Summable B ∧ (∀ j, 0≤ B j) ∧ (∑' j, B j) ≤ 16*L ∧
      ∀ j : ℤ, ∀ x∈Ico (j:ℝ) (j+1), v (x/L) ≤ B j := by
  let a := 6*L
  have hp : 0<L := lt_of_lt_of_le zero_lt_one hL
  have ha : 0<a := by dsimp [a]; positivity
  have h := radial_cell_summable (majorant_antitone ha) (majorant_nonneg a) (majorant_half_integrable ha)
  have h0 : majorant a 0=1 := by simp [majorant]
  rw [h0,majorant_half ha] at h
  refine ⟨_,h.1,(fun j => majorant_nonneg _ _),h.2.trans ?_,?_⟩
  · dsimp [a]; linarith
  intro j x hx
  have h' := radial_cell_dominates (majorant_antitone ha) j hx
  have he : majorant a |x|=majorant a x := by simp [majorant]
  rw [he] at h'
  exact (v_le_majorant _).trans ((majorant_scale hp x).le.trans h')

theorem v_cellEnvelope {L : ℝ} (hL : 1≤L) : W8.HasCellEnvelope (fun x => (v (x/L):ℂ)) := by
  obtain ⟨B,hB,h₀,_,hh⟩ := v_cell_sums hL
  exact ⟨B,hB,h₀,fun j x hx => by simpa [Real.norm_of_nonneg (v_nonneg _)] using! hh j x hx⟩

theorem w_cellEnvelope {L : ℝ} (hL : 1≤L) : W8.HasCellEnvelope (fun x => (w (x/L):ℂ)) := by
  obtain ⟨B,hB,h₀,_,hh⟩ := v_cell_sums hL
  exact ⟨B,hB,h₀,fun j x hx => by simpa [Real.norm_of_nonneg (w_nonneg _)] using! (w_le_v _).trans (hh j x hx)⟩

theorem window_tail {b : ℝ} (hb : 6≤b) :
    (∫ x in {s : ℝ | b < |s|}, v x) ≤ 2*6^8/(7*b^7) := by
  let F (x : ℝ) := ({s : ℝ | b < |s|}:Set ℝ).indicator v x
  have hE : MeasurableSet {s : ℝ | b < |s|} := measurableSet_lt measurable_const continuous_abs.measurable
  have he (x : ℝ) : F |x|=F x := by
    by_cases hx : b < |x|
    · have hy : b < abs (abs x) := by simpa using! hx
      simp only [F,indicator_of_mem (show x∈{s : ℝ | b < |s|} from hx), indicator_of_mem (show |x|∈{s : ℝ | b < |s|} from hy)]
      rcases le_total 0 x with h|h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h,v_even]
    · have hy : ¬ b < abs (abs x) := by simpa using! hx
      simp [F,hx,hy]
  have hi := integral_comp_abs (f:=F)
  simp only [he,F,integral_indicator hE] at hi
  have hr : (∫ x in {s : ℝ | b < |s|}, v x ∂volume.restrict (Ioi 0))=∫ x in Ioi b, v x := by
    rw [Measure.restrict_restrict hE]
    have hs : {s : ℝ | b < |s|} ∩ Ioi 0 = Ioi b := by
      ext x
      simp only [mem_inter_iff,mem_Ioi,mem_setOf_eq]
      constructor
      · rintro ⟨h,hp⟩
        rwa [abs_of_pos hp] at h
      · intro h
        have hp : 0<x := by linarith
        exact ⟨by rwa [abs_of_pos hp],hp⟩
    rw [hs]
  rw [hr] at hi
  have hcomp := setIntegral_mono_on v_integrable.integrableOn ((majorant_half_integrable (by norm_num : 0<(6:ℝ))).mono_set
    (Ioi_subset_Ioi (by linarith : 0≤b))) measurableSet_Ioi (fun x _ => v_le_majorant x)
  rw [majorant_ray (by norm_num) hb] at hcomp
  rw [hi,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hcomp (by norm_num)

theorem w_tail_le_v {b : ℝ} : (∫ x in {s : ℝ | b < |s|}, w x) ≤ ∫ x in {s : ℝ | b < |s|}, v x :=
  integral_mono w_integrable.integrableOn v_integrable.integrableOn w_le_v

#print axioms v_cell_sums
#print axioms window_tail
#print axioms w_cellEnvelope
end Work2.QuantWindows
