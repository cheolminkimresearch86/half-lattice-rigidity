module

public import Work2.W8CutoffDerivative
public import Work2.W8InnerNorms
public import Work2.W8RadialCells

@[expose] public section

/-! Weighted snapping to an integer on the local parity event. -/
open MeasureTheory Set
noncomputable section
namespace Work2.Cutoffs

def edgePolynomial (γ : ℝ) (hp : 0<γ) (x : ℝ) := (inverse (edge (polynomialKernel γ hp)) x).re

private theorem sin_integer_error (u : ℝ) (k : ℤ) :
    |Real.sin (Real.pi*u)| ≤ Real.pi*|u-(k:ℝ)| := by
  have hz : |(-1:ℝ)^k|=1 := by rw [←Real.norm_eq_abs,norm_zpow];simp
  have h := Real.abs_sin_le_abs (x:=Real.pi*u-(k:ℝ)*Real.pi)
  rw [Real.sin_sub_int_mul_pi,abs_mul,hz,one_mul,
    show Real.pi*u-(k:ℝ)*Real.pi=Real.pi*(u-k) by ring,abs_mul,abs_of_pos Real.pi_pos] at h
  exact h

theorem edge_snap_on_integer {γ δ u : ℝ} (hp : 0<γ) (hu : γ<1/8) (hd : δ≤1/16)
    {k : ℤ} (hk : |u-(k:ℝ)|<δ) :
    |edgePolynomial γ hp u - (if |u|<δ then 1 else 0)| ≤ 4*δ*envelope γ u := by
  let K := polynomialKernel γ hp
  have hdpos := lt_of_le_of_lt (abs_nonneg _) hk
  by_cases hkz : k=0
  · subst k
    simp only [Int.cast_zero,sub_zero] at hk
    have he : envelope γ u=1 := by
      rw [envelope_max hp,max_eq_left (by linarith : |u|≤1)]
      have h1 : γ*|u|≤1 := (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (by linarith)
      simp [max_eq_left h1]
    rw [if_pos hk,he,mul_one]
    have H := edge_snapping K hp.le hu u 0
    have h0 : inverse (edge K) 0 = 1 := by simpa using! edge_cardinal K 0
    rw [h0,sub_zero] at H
    have Hre := Complex.abs_re_le_norm (inverse (edge K) u -1)
    simp only [Complex.sub_re,Complex.one_re] at Hre
    exact Hre.trans (H.trans (by linarith))
  · have hki : 1≤|(k:ℝ)| := by exact_mod_cast (show 1≤|k| by have := abs_pos.mpr hkz;omega)
    have Habs := norm_sub_norm_le (k:ℝ) u
    rw [Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_sub_comm] at Habs
    have hul : 15/16 ≤ |u| := by linarith
    have hupos : 0 < |u| := by linarith
    have hne := abs_pos.mp hupos
    rw [if_neg (by linarith : ¬ |u|<δ),sub_zero]
    have hS : |sineKernel u| ≤ δ/|u| := by
      rw [sineKernel_of_ne_zero hne,abs_div,abs_mul,abs_of_pos Real.pi_pos]
      apply (div_le_div_iff₀ (mul_pos Real.pi_pos hupos) hupos).2
      have h' := sin_integer_error u k
      nlinarith only [mul_le_mul_of_nonneg_right (h'.trans (mul_le_mul_of_nonneg_left hk.le Real.pi_pos.le)) hupos.le]
    have hS' : |sineKernel u| ≤ 4*δ*min 1 |u|⁻¹ := by
      apply hS.trans
      rcases le_total 1 |u| with h1|h1
      · rw [min_eq_right ((inv_le_one₀ hupos).2 h1),div_eq_mul_inv]
        gcongr; linarith
      · rw [min_eq_left ((one_le_inv₀ hupos).2 h1),mul_one,div_le_iff₀ hupos]
        nlinarith [mul_nonneg hdpos.le (sub_nonneg.mpr hul)]
    apply (Complex.abs_re_le_norm (inverse (edge K) u)).trans
    rw [inverse_edge,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have hρ := polynomial_inverse_decay (mul_ne_zero hp.ne' hne)
    rw [inverse_polynomialKernel]
    rw [envelope,if_neg hne,←mul_assoc]
    exact mul_le_mul hS' hρ (norm_nonneg _) (by positivity)

#print axioms edge_snap_on_integer
end Work2.Cutoffs
