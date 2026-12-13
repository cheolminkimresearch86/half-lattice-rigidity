module

public import Work2.PrimePowerCorrection
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

/-! Stieltjes partial summation for the normalized diagonal coefficient on log-frequency space. -/
noncomputable section
open Finset Set Filter MeasureTheory ArithmeticFunction
open scoped Topology
namespace Work2.Arithmetic

theorem mangoldt_square_real {x : ℝ} (hx : 1≤x) :
    |mangoldtSquareSum ⌊x⌋₊ - (Real.log x)^2/2| ≤ 10*Real.log x+128 := by
  have hp : 1≤⌊x⌋₊ := (Nat.one_le_floor_iff _).mpr hx
  let y := (⌊x⌋₊:ℝ)
  have hy : 1≤y := by dsimp [y];exact_mod_cast hp
  have hle : y≤x := Nat.floor_le (by linarith)
  have hl := Real.log_le_log (zero_lt_one.trans_le hy) hle
  have hh : 0≤Real.log y := Real.log_nonneg hy
  have h' := Nat.lt_floor_add_one x
  have hx' : x≤2*y := by dsimp [y] at *;linarith
  have H := Real.log_le_log (zero_lt_one.trans_le hx) hx'
  rw [Real.log_mul (by norm_num) (by linarith : y≠0)] at H
  have hg := Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))
  have hgap : Real.log x-Real.log y≤1 := by linarith
  have hs := mangoldt_square_explicit (show 0<⌊x⌋₊ by omega)
  change |mangoldtSquareSum ⌊x⌋₊-(Real.log y)^2/2| ≤ 9*Real.log y+128 at hs
  apply abs_le.mpr
  constructor
  · nlinarith [(abs_le.mp hs).1,mul_nonneg (sub_nonneg.mpr hgap) (add_nonneg hh (Real.log_nonneg hx))]
  · nlinarith [(abs_le.mp hs).2,mul_nonneg (sub_nonneg.mpr hl) (add_nonneg hh (Real.log_nonneg hx))]

def logFrequency (l : ℝ) (m : ℕ) := Real.log m/l
def diagonalWeight (l : ℝ) (m : ℕ) := ((vonMangoldt m)^2/m)/l^2
def diagonalAtoms (l U : ℝ) := Finset.Ioc 0 ⌊Real.exp (l*U)⌋₊

theorem diagonal_cdf_error {l U s : ℝ} (hl : 1≤l) (hs : 0≤s) (hsU : s≤U) :
    |(∑ m ∈ diagonalAtoms l U, if logFrequency l m ≤ s then diagonalWeight l m else 0) - s^2/2|
      ≤ (10*U+128)/l := by
  have hp := zero_lt_one.trans_le hl
  have H (y : ℝ) {m : ℕ} (hm : 0<m) : logFrequency l m ≤ y ↔ m ≤ ⌊Real.exp (l*y)⌋₊ := by
    rw [logFrequency,div_le_iff₀ hp,Real.log_le_iff_le_exp (by exact_mod_cast hm),Nat.le_floor_iff (Real.exp_pos _).le,mul_comm]
  have he : (diagonalAtoms l U).filter (fun m => logFrequency l m≤s) = diagonalAtoms l s := by
    ext m
    simp only [diagonalAtoms,Finset.mem_filter,Finset.mem_Ioc]
    constructor
    · exact fun h => ⟨h.1.1,(H s h.1.1).mp h.2⟩
    · intro h
      have hb := (H s h.1).mpr h.2
      exact ⟨⟨h.1,(H U h.1).mp (hb.trans hsU)⟩,hb⟩
  rw [←Finset.sum_filter,he]
  simp only [diagonalWeight,←sum_div]
  change |mangoldtSquareSum ⌊Real.exp (l*s)⌋₊/l^2 - s^2/2|≤_
  have hb := mangoldt_square_real (x:=Real.exp (l*s)) (Real.one_le_exp (by positivity))
  rw [Real.log_exp] at hb
  rw [show mangoldtSquareSum ⌊Real.exp (l*s)⌋₊/l^2 - s^2/2 =
    (mangoldtSquareSum ⌊Real.exp (l*s)⌋₊-(l*s)^2/2)/l^2 by field_simp [hp.ne'] <;> ring,abs_div,abs_of_pos (sq_pos_of_pos hp)]
  apply (div_le_div_of_nonneg_right hb (sq_nonneg l)).trans
  apply (div_le_div_iff₀ (sq_pos_of_pos hp) hp).2
  nlinarith [mul_nonneg (sq_nonneg l) (sub_nonneg.mpr hsU),mul_nonneg hp.le (sub_nonneg.mpr hl)]

private theorem finite_stieltjes {ι : Type*} (I : Finset ι) (w u : ι → ℝ) {U : ℝ} (hU : 0≤U)
    (hu : ∀ i ∈ I,u i∈Icc 0 U) {H H' : ℝ→ℂ} (hH : ∀ x, HasDerivAt H (H' x) x) (hc : Continuous H') :
    (∑ i ∈ I,(w i:ℂ)*H (u i)) = (∑ i ∈ I,(w i:ℂ))*H U -
      ∫ x in Set.Ioc 0 U, (∑ i ∈ I, if u i<x then (w i:ℂ) else 0) * H' x := by
  classical
  let g (i : ι) := (Set.Ioi (u i)).indicator (fun x => (w i:ℂ)*H' x)
  have hm (i) : IntegrableOn (g i) (Set.Ioc 0 U) :=
    ((continuous_const.mul hc : Continuous (fun x => (w i:ℂ)*H' x)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self |>.indicator measurableSet_Ioi
  have hE (i) (hi : i∈I) : (∫ x in Set.Ioc 0 U, g i x) = (w i:ℂ)*(H U-H (u i)) := by
    rw [show g i = _ from rfl,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
      Set.inter_comm,Ioc_inter_Ioi,max_eq_right (hu i hi).1,integral_const_mul,
      ←intervalIntegral.integral_of_le (hu i hi).2,intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hH x) (hc.intervalIntegrable _ _)]
  have hf (x : ℝ) : (∑ i ∈ I, if u i<x then (w i:ℂ) else 0) * H' x = ∑ i ∈ I,g i x := by
    rw [sum_mul];apply sum_congr rfl;intro i _
    by_cases h : u i<x <;> simp [g,h,Set.indicator]
  simp_rw [hf]
  rw [integral_finsetSum I (fun i _ => hm i),sum_congr rfl hE,sum_mul,←sum_sub_distrib]
  apply sum_congr rfl;intro i _;ring



/-- Explicit half-line pairing for a test vanishing at the outer support endpoint. -/
theorem diagonal_half_pairing {H H' : ℝ → ℂ} (hH : ∀ x, HasDerivAt H (H' x) x) (hc : Continuous H')
    {l U D : ℝ} (hl : 1≤l) (hU : 0≤U) (hEnd : H U=0) (hD : 0≤D) (hbound : ∀ x∈Set.Icc 0 U, ‖H' x‖≤D) :
    ‖(∑ m ∈ diagonalAtoms l U, (diagonalWeight l m:ℂ)*H (logFrequency l m)) -
      ∫ x in Set.Ioc 0 U, (x:ℂ)*H x‖ ≤ ((10*U+128)/l)*D*U := by
  let I := diagonalAtoms l U
  let w := diagonalWeight l
  let u := logFrequency l
  let F (x : ℝ) : ℝ := ∑ m ∈ I, if u m<x then w m else 0
  let G (x : ℝ) : ℝ := x^2/2
  let E := (10*U+128)/l
  let J := Set.Ioc 0 U
  have hlp := zero_lt_one.trans_le hl
  have hu (m : ℕ) (hm : m∈I) : u m∈Set.Icc 0 U := by
    obtain ⟨hm1,hmU⟩ := Finset.mem_Ioc.mp hm
    refine ⟨div_nonneg (Real.log_nonneg (by exact_mod_cast hm1 : (1:ℝ)≤m)) hlp.le,?_⟩
    apply (div_le_iff₀ hlp).mpr
    rw [Real.log_le_iff_le_exp (by exact_mod_cast hm1 : (0:ℝ)<m),mul_comm]
    exact (Nat.le_floor_iff (Real.exp_pos _).le).mp hmU
  have H₁ := finite_stieltjes I w u hU hu hH hc
  rw [hEnd,mul_zero,zero_sub] at H₁
  have he (x : ℝ) : (∑ i ∈ I, if u i<x then (w i:ℂ) else 0)=(F x:ℂ) := by simp [F,apply_ite]
  simp_rw [he] at H₁
  have hG (x : ℝ) : HasDerivAt (fun y => (G y:ℂ)) (x:ℂ) x := by
    apply HasDerivAt.ofReal_comp
    convert (((hasDerivAt_id x).pow 2).div_const 2) using 1 <;> simp [G] <;> ring
  have hcont : Continuous H := continuous_iff_continuousAt.mpr fun x => (hH x).continuousAt
  have H₂ := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a:=0) (b:=U) (fun x _ => hG x)
    (fun x _ => hH x) (Complex.continuous_ofReal.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le hU,intervalIntegral.integral_of_le hU,hEnd,mul_zero] at H₂
  simp only [G,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,Complex.ofReal_zero,
    zero_mul,sub_zero,zero_sub] at H₂
  have hmem : ∀ᵐ x ∂volume.restrict J, x ∈ Set.Ioc 0 U := ae_restrict_mem measurableSet_Ioc
  have hAE : ∀ᵐ x ∂volume.restrict J, |F x-G x| ≤ E := by
    filter_upwards [hmem,
      (Set.countable_range u).ae_notMem (volume.restrict J)] with x hx hnot
    have he' (m) : (if u m<x then w m else 0)=(if u m≤x then w m else 0) := by
      simp [lt_iff_le_and_ne,show u m≠x from fun h => hnot ⟨m,h⟩]
    simpa only [F,G,E,he'] using diagonal_cdf_error hl hx.1.le hx.2
  have hAEm : Measurable F := Finset.measurable_sum _ (fun i _ => measurable_const.ite measurableSet_Ioi measurable_const)
  have hiG : IntegrableOn (fun x => (G x:ℂ)*H' x) J :=
    ((show Continuous (fun x => (G x:ℂ)*H' x) by dsimp [G];fun_prop).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hE' : 0≤E := by dsimp [E];positivity
  have hnorm : ∀ᵐ x ∂volume.restrict J, ‖((F x:ℂ)-(G x:ℂ))*H' x‖ ≤ E*D := by
    filter_upwards [hAE,hmem] with x hx hx'
    rw [norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul hx (hbound x (Ioc_subset_Icc_self hx')) (norm_nonneg _) hE'
  have hfin : volume J < ⊤ := measure_Ioc_lt_top
  have hiD : IntegrableOn (fun x => ((F x:ℂ)-(G x:ℂ))*H' x) J :=
    (integrableOn_const hfin.ne).mono' (((Complex.measurable_ofReal.comp hAEm).sub
      (show Measurable (fun x => (G x:ℂ)) by dsimp [G];fun_prop)).mul hc.measurable).aestronglyMeasurable hnorm
  have hiF : IntegrableOn (fun x => (F x:ℂ)*H' x) J := (hiD.add hiG).congr (ae_of_all _ fun x => by change ((F x:ℂ)-(G x:ℂ))*H' x+(G x:ℂ)*H' x=_;ring)
  have hi := norm_setIntegral_le_of_norm_le_const_ae hfin hnorm
  have hV : volume.real J=U := by simp [J,measureReal_def,Real.volume_Ioc,hU]
  rw [hV] at hi
  change ‖(∑ m ∈ I, (w m:ℂ)*H (u m)) - ∫ x in Set.Ioc 0 U, (x:ℂ)*H x‖ ≤ _
  have H₃ := congrArg Neg.neg H₂.symm
  rw [neg_neg] at H₃
  rw [H₁,H₃]
  change ‖-(∫ x in J, (F x:ℂ)*H' x) - (-(∫ x in J, (G x:ℂ)*H' x))‖ ≤ _
  rw [neg_sub_neg,←norm_neg,neg_sub,←integral_sub hiF hiG]
  simpa only [sub_mul] using hi

#print axioms mangoldt_square_real
#print axioms diagonal_cdf_error
#print axioms diagonal_half_pairing
end Work2.Arithmetic
