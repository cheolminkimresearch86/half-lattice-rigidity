module

public import Work2.Sine
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic

@[expose] public section

/-! Appendix A. Local snapping is formulated on occurrence labels. A
configuration may send different labels to the same position. -/
namespace Work2.W8
open Set

def closeHalf (δ u : ℝ) : Prop := ∃ k : ℤ, |u-(k:ℝ)/2| < δ

def windowGood {ι : Type*} (x : ι → ℝ) (δ : ℝ) : Prop :=
  ∀ a b, closeHalf δ (x a-x b)

def snappedParity {ι : Type*} (k : ι → ℤ) : Prop :=
  ∀ a b, (k a-k b)%2 = 0

private theorem same_half {i j : ℤ} {s : ℝ} (h : |s-(i:ℝ)/2| < 1/4)
    (h' : |s-(j:ℝ)/2| < 1/4) : i = j := by
  have h₁ : (i:ℝ) < j+1 := by obtain ⟨ha,hb⟩ := abs_lt.mp h; obtain ⟨hc,hd⟩ := abs_lt.mp h'; linarith
  have h₂ : (j:ℝ) < i+1 := by obtain ⟨ha,hb⟩ := abs_lt.mp h; obtain ⟨hc,hd⟩ := abs_lt.mp h'; linarith
  have h₃ : i < j+1 := by exact_mod_cast h₁
  have h₄ : j < i+1 := by exact_mod_cast h₂
  omega

/-- Choosing a single anchor label in a defect-free window gives a
consistent half-grid snapping, with the original pair tolerance. -/
theorem exists_window_snapping {ι : Type*} (x : ι → ℝ) (anchor : ι) {δ : ℝ}
    (hd : δ ≤ 1/16) (hG : windowGood x δ) :
    ∃ k : ι → ℤ, ∀ a b, |(x a-x b)-((k a-k b:ℤ):ℝ)/2| < δ := by
  choose k hk using (fun a => hG a anchor)
  refine ⟨k,fun a b => ?_⟩
  obtain ⟨p,hp⟩ := hG a b
  have hc : |(x a-x b)-((k a-k b:ℤ):ℝ)/2| < 1/4 := by
    obtain ⟨al,ar⟩ := abs_lt.mp (hk a)
    obtain ⟨bl,br⟩ := abs_lt.mp (hk b)
    rw [Int.cast_sub]
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have he : p=k a-k b := same_half (hp.trans_le (by linarith)) hc
  rwa [← he]

theorem near_iff_same_snap {ι : Type*} (x : ι → ℝ) (k : ι → ℤ) {δ : ℝ}
    (hd : δ ≤ 1/16) (hs : ∀ a b, |(x a-x b)-((k a-k b:ℤ):ℝ)/2| < δ) (a b : ι) :
    |x a-x b| < δ ↔ k a = k b := by
  constructor
  · intro h
    have h0 : |(x a-x b)-((0:ℤ):ℝ)/2| < 1/4 := by simpa using h.trans_le (show δ ≤ 1/4 by linarith)
    have := same_half ((hs a b).trans_le (by linarith)) h0
    omega
  · intro h
    simpa [h] using hs a b

theorem opposite_witness {ι : Type*} (k : ι → ℤ) (hmix : ¬snappedParity k) (a : ι) :
    ∃ c, (k c-k a)%2 = 1 := by
  by_contra! h
  apply hmix
  intro b c
  have := h b
  have := h c
  omega

private theorem sine_near_zero (s : ℝ) (hs : |s| ≤ 1/16) : 1/2 ≤ sineKernel s := by
  wlog h : 0 ≤ s generalizing s
  · have := this (-s) (by simpa using hs) (by linarith)
    simpa only [sineKernel_neg] using this
  by_cases hz : s=0
  · norm_num [hz]
  have hp := Real.pi_pos
  have hx : 0 < Real.pi*s := mul_pos hp (lt_of_le_of_ne h (Ne.symm hz))
  have hle : Real.pi*s ≤ Real.pi/2 := by
    rw [abs_of_nonneg h] at hs
    nlinarith [mul_le_mul_of_nonneg_left hs hp.le]
  have hj := Real.mul_le_sin hx.le hle
  rw [sineKernel_of_ne_zero hz,le_div_iff₀ hx]
  have h2 : 1/2 ≤ 2/Real.pi := (le_div_iff₀ hp).mpr (by linarith [Real.pi_lt_four])
  exact (mul_le_mul_of_nonneg_right h2 hx.le).trans hj

private theorem sine_numerator_odd (m : ℤ) (u : ℝ) (hm : Odd m) (hu : |u-(m:ℝ)/2| ≤ 1/16) :
    ∃ r : ℝ, 1/2 ≤ r ∧ Real.sin (Real.pi*u) = (-1:ℝ)^(m/2)*r := by
  let e := u-(m:ℝ)/2
  have hπ := Real.pi_pos
  have hm' : m = 2*(m/2)+1 := by have := Int.odd_iff.mp hm; omega
  have hm'' : (m:ℝ) = 2*((m/2:ℤ):ℝ)+1 := by exact_mod_cast hm'
  have hcos : 1/2 ≤ Real.cos (Real.pi*e) := by
    rw [← Real.cos_pi_div_three, ← Real.cos_abs (Real.pi*e)]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
    rw [abs_mul,abs_of_pos hπ]
    exact (mul_le_mul_of_nonneg_left hu hπ.le).trans (by linarith)
  refine ⟨_,hcos,?_⟩
  have he : Real.pi*u = (Real.pi*e+Real.pi/2)+((m/2:ℤ):ℝ)*Real.pi := by
    dsimp [e]; nlinarith [congrArg (Real.pi * ·) hm'']
  rw [he, Real.sin_add_int_mul_pi, Real.sin_add_pi_div_two]

/-- Witness bound before summation. Two differences from the third label
snap to the same odd half-integer, and the first pair is near. -/
theorem sinc_witness_lower (u v R : ℝ) (hR : 0<R) (m : ℤ) (hm : Odd m)
    (hu : |u-(m:ℝ)/2| ≤ 1/16) (hv : |v-(m:ℝ)/2| ≤ 1/16)
    (hne : |u-v| ≤ 1/16) (hU : |u| ≤ 2*R) (hV : |v| ≤ 2*R) :
    1/(320*R^2) < sineKernel (u-v) * sineKernel u * sineKernel v := by
  have hπ := Real.pi_pos
  have hu' := abs_le.mp hu
  have hv' := abs_le.mp hv
  have hm0 : m ≠ 0 := by have := Int.odd_iff.mp hm; omega
  have huv : 0 < u*v := by
    rcases lt_or_gt_of_ne hm0 with h|h
    · have hm1 : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      exact mul_pos (by linarith) (by linarith)
  have un : u ≠ 0 := left_ne_zero_of_mul huv.ne'
  have vn : v ≠ 0 := right_ne_zero_of_mul huv.ne'
  obtain ⟨r,hr,hs⟩ := sine_numerator_odd m u hm hu
  obtain ⟨s,ht,hv₁⟩ := sine_numerator_odd m v hm hv
  have hsgn : (-1:ℝ)^(m/2)*(-1:ℝ)^(m/2)=1 := by
    rw [←mul_zpow]; norm_num
  have hnum : 1/4 ≤ Real.sin (Real.pi*u)*Real.sin (Real.pi*v) := by
    rw [hs,hv₁,show ((-1:ℝ)^(m/2)*r)*((-1:ℝ)^(m/2)*s) =
        ((-1:ℝ)^(m/2)*(-1:ℝ)^(m/2))*(r*s) by ring,hsgn,one_mul]
    nlinarith [mul_le_mul hr ht (by norm_num) (by linarith)]
  have hden : 0 < (Real.pi*u)*(Real.pi*v) := by
    rw [show (Real.pi*u)*(Real.pi*v)=Real.pi^2*(u*v) by ring]
    positivity
  have hden' : (Real.pi*u)*(Real.pi*v) ≤ (2*Real.pi*R)^2 := by
    have hab := mul_le_mul hU hV (abs_nonneg _) (by positivity)
    rw [←abs_mul, abs_of_pos huv] at hab
    nlinarith [mul_le_mul_of_nonneg_left hab (sq_nonneg Real.pi)]
  have hp : 1/(4*(2*Real.pi*R)^2) ≤ sineKernel u * sineKernel v := by
    rw [sineKernel_of_ne_zero un,sineKernel_of_ne_zero vn,div_mul_div_comm,le_div_iff₀ hden,
      div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hnum (show 0 ≤ 4*(2*Real.pi*R)^2 by positivity)]
  have hπ2 : Real.pi^2 < 10 := by nlinarith [Real.pi_lt_d4]
  have hc : 1/(320*R^2) < (1/2)*(1/(4*(2*Real.pi*R)^2)) := by
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right hπ2 (sq_pos_of_pos hR)]
  rw [mul_assoc]
  exact hc.trans_le (mul_le_mul (sine_near_zero _ hne) hp (by positivity) (by linarith [sine_near_zero _ hne]))

/-- Every ordered near pair in a mixed good window has an explicitly
distinct third label and the manuscript's positive quantitative H bound. -/
theorem mixed_window_third {ι : Type*} (x : ι → ℝ) {R δ : ℝ} (hR : 0<R) (hd : δ ≤ 1/16)
    (hI : ∀ a, x a ∈ Icc (-R) R) (k : ι → ℤ)
    (hs : ∀ a b, |(x a-x b)-((k a-k b:ℤ):ℝ)/2| < δ)
    (hmix : ¬snappedParity k) (a b : ι) (hab : a ≠ b) (hnear : |x a-x b| < δ) :
    ∃ c, a ≠ c ∧ b ≠ c ∧
      1/(320*R^2) < sineKernel (x a-x b) * sineKernel (x c-x a) * sineKernel (x c-x b) := by
  have he := (near_iff_same_snap x k hd hs a b).mp hnear
  obtain ⟨c,hodd⟩ := opposite_witness k hmix a
  have hcad : c≠a := by rintro rfl; simp at hodd
  have hcbd : c≠b := by rintro rfl; simp [he] at hodd
  have hv := (hs c b).le.trans hd
  rw [←he] at hv
  have hgap (i j : ι) : |x i-x j| ≤ 2*R := abs_le.mpr ⟨by linarith [(hI i).1,(hI j).2],by linarith [(hI j).1,(hI i).2]⟩
  have hdif : x c-x a-(x c-x b) = -(x a-x b) := by ring
  have hh := sinc_witness_lower (x c-x a) (x c-x b) R hR (k c-k a) (Int.odd_iff.mpr hodd)
    ((hs c a).le.trans hd) hv (by simpa only [hdif, abs_neg] using hnear.le.trans hd) (hgap c a) (hgap c b)
  exact ⟨c,hcad.symm,hcbd.symm,by simpa only [hdif, sineKernel_neg] using hh⟩

#print axioms exists_window_snapping
#print axioms mixed_window_third
end Work2.W8
