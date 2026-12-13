module

public import Work2.ErgodicConclusion
public import Work2.CardinalLimit
public import Work2.SineFourier

@[expose] public section

/-! Printed v0.9.4 finite zero- and Nyquist-frequency windows, Sections 2 and 5. -/
open Filter MeasureTheory
open scoped Topology BigOperators

namespace Work2.W8
open Windows

noncomputable def zZero (m : ℕ) (N : ℤ → ℕ) : ℝ :=
  centeredWindow (fun i N => (N (i:ℤ):ℝ)) m N

noncomputable def zOne (m : ℕ) (N : ℤ → ℕ) : ℝ :=
  centeredWindow (fun i N => (-1:ℝ)^i * (N (i:ℤ):ℝ)) m N

theorem zZero_sub_one (m : ℕ) (hm : m ≠ 0) (N : ℤ → ℕ) :
    zZero m N - 1 = centeredWindow centeredOccupation m N := by
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm
  simp only [zZero, centeredWindow, centeredOccupation, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

theorem zOne_centered (m : ℕ) (N : ℤ → ℕ) :
    zOne m N = centeredWindow (fun i N => (-1:ℝ)^i * centeredOccupation i N) m N := by
  simp [zOne, centeredWindow, centeredOccupation, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, sum_even_alternating]

theorem zOne_abs_on_event (m : ℕ) {N : ℤ → ℕ} (hN : N ∈ vacant 1 ∪ vacant 0) :
    |zOne m N| = zZero m N := by
  have hpos : 0 ≤ zZero m N := by unfold zZero centeredWindow; positivity
  rcases hN with hN | hN
  · suffices zOne m N = zZero m N by rw [this, abs_of_nonneg hpos]
    unfold zOne zZero centeredWindow
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rcases Nat.even_or_odd i with hi | hi
    · simp [hi.neg_one_pow]
    · have hz := hN (i:ℤ) (by obtain ⟨k,hk⟩ := hi; omega)
      simp [hz]
  · suffices zOne m N = -zZero m N by rw [this, abs_neg, abs_of_nonneg hpos]
    unfold zOne zZero centeredWindow
    rw [← neg_div, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rcases Nat.even_or_odd i with hi | hi
    · have hz := hN (i:ℤ) (by obtain ⟨k,hk⟩ := hi; omega)
      simp [hz]
    · simp [hi.neg_one_pow]

theorem summable_referenceCov : Summable (fun j : ℤ => |referenceCov j|) := by
  have hsingle : Summable (fun j : ℤ => if j = 0 then (1/2:ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) (by simp)
  apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _ (hsingle.add summable_cardinalMajorant)
  intro j
  have h := abs_sineKernel_scaled_le 1 ((j:ℝ)/2) (by norm_num)
  simp only [one_mul] at h
  change |halfSine j| ≤ _ at h
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, div_pow] at hs
  have hb : 0 ≤ (if j = 0 then (1/2:ℝ) else 0) := by split <;> norm_num
  calc |referenceCov j| ≤ |if j = 0 then (1/2:ℝ) else 0| + |halfSine j ^ 2 / 4| :=
          abs_sub _ _
    _ ≤ _ := by
      rw [abs_of_nonneg hb, abs_of_nonneg (by positivity : 0 ≤ halfSine j^2/4)]
      simp only [div_eq_mul_inv] at hs ⊢
      nlinarith

private theorem signed_sum_bound (m : ℕ) :
    |∑ i ∈ Finset.range (2*m), ∑ j ∈ Finset.range (2*m),
      (-1:ℝ)^i * (-1)^j * referenceCov ((j:ℤ)-i)| ≤
      (2*(m:ℝ)) * ∑' k:ℤ, |referenceCov k| := by
  let R := Finset.range (2*m)
  have hrow (i : ℕ) :
      |∑ j ∈ R, (-1:ℝ)^i * (-1)^j * referenceCov ((j:ℤ)-i)| ≤ ∑' k:ℤ, |referenceCov k| := by
    calc
      _ ≤ ∑ j ∈ R, |(-1:ℝ)^i * (-1)^j * referenceCov ((j:ℤ)-i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ R, |referenceCov ((j:ℤ)-i)| := by simp [abs_mul, abs_pow]
      _ = ∑ k ∈ R.image (fun j : ℕ => (j:ℤ)-i), |referenceCov k| := by
        rw [Finset.sum_image]; intro a _ b _ h; exact Nat.cast_injective (R:=ℤ) (sub_left_inj.mp h)
      _ ≤ _ := summable_referenceCov.sum_le_tsum _ (fun _ _ => abs_nonneg _)
  calc
    _ ≤ ∑ i ∈ R, |∑ j ∈ R, (-1:ℝ)^i * (-1)^j * referenceCov ((j:ℤ)-i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ R, ∑' k:ℤ, |referenceCov k| := Finset.sum_le_sum (fun i _ => hrow i)
    _ = _ := by simp [R,nsmul_eq_mul]

variable {Q : Measure (ℤ → ℕ)} {c : ℝ}

theorem zZero_l2 (hij : ∀ i j, Integrable (fun N => centeredOccupation i N * centeredOccupation j N) Q)
    (hcov : PairCovarianceFormula Q c) :
    Tendsto (fun m => ∫ N, (zZero m N - 1)^2 ∂Q) atTop (𝓝 0) := by
  apply (centeredWindow_mean_square_tendsto _ _ _ hij hcov).congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  simp only [zZero_sub_one m (by omega)]

private theorem signed_cov (hcov : PairCovarianceFormula Q c) (i j : ℕ) :
    (∫ N, ((-1:ℝ)^i * centeredOccupation i N) * ((-1)^j * centeredOccupation j N) ∂Q) =
      (-1:ℝ)^i * (-1)^j * referenceCov ((j:ℤ)-i) + c/2 := by
  simp_rw [show ∀ a b x y:ℝ, (a*x)*(b*y)=(a*b)*(x*y) by intros; ring,
    integral_const_mul, hcov i j]
  have hs (n : ℕ) : ((-1:ℝ)^n)^2=1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have he : ((j:ℤ)-(i:ℤ)=0) ↔ i=j := by omega
  simp only [referenceCov, he]
  linear_combination (c/2 * ((-1:ℝ)^j)^2) * hs i + (c/2) * hs j

theorem zOne_second_bound (hij : ∀ i j, Integrable (fun N => centeredOccupation i N * centeredOccupation j N) Q)
    (hcov : PairCovarianceFormula Q c) (m : ℕ) (hm : m ≠ 0) :
    |(∫ N, (zOne m N)^2 ∂Q) - 2*c| ≤ (1/(m:ℝ)) * (2 * ∑' k:ℤ, |referenceCov k|) := by
  let R := Finset.range (2*m)
  let Y (i : ℕ) (N : ℤ → ℕ) := (-1 : ℝ)^i * centeredOccupation i N
  have hI (i j : ℕ) : Integrable (fun N => Y i N * Y j N) Q := by
    simpa only [Y, mul_mul_mul_comm] using (hij i j).const_mul (((-1:ℝ)^i) * (-1)^j)
  have hrow (i : ℕ) : Integrable (fun N => ∑ j ∈ R, Y i N * Y j N) Q :=
    integrable_finsetSum _ fun j _ => hI i j
  have h1 : (∫ N, (zOne m N)^2 ∂Q) =
      (∑ i ∈ R, ∑ j ∈ R, ((-1:ℝ)^i * (-1)^j * referenceCov ((j:ℤ)-i) + c/2)) / (m:ℝ)^2 := by
    simp only [zOne_centered, centeredWindow_sq, integral_div]
    change (∫ N, ∑ i ∈ R, ∑ j ∈ R, Y i N * Y j N ∂Q) / _ = _
    rw [integral_finsetSum R (fun i _ => hrow i)]
    simp_rw [integral_finsetSum R (fun j _ => hI _ j)]
    simp only [Y, signed_cov hcov]
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm
  have H := signed_sum_bound m
  change |∑ i ∈ R, ∑ j ∈ R, _| ≤ _ at H
  rw [h1]
  simp_rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, R, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  rw [show ∀ x:ℝ, (x+2*(m:ℝ)*(2*m*(c/2)))/(m:ℝ)^2-2*c = x/(m:ℝ)^2 by
    intro x; field_simp <;> ring, abs_div, abs_of_nonneg (sq_nonneg (m:ℝ))]
  apply (div_le_iff₀ (sq_pos_of_ne_zero hm')).2
  convert H using 1 <;> field_simp <;> ring

theorem zOne_second_limit (hij : ∀ i j, Integrable (fun N => centeredOccupation i N * centeredOccupation j N) Q)
    (hcov : PairCovarianceFormula Q c) :
    Tendsto (fun m => ∫ N, (zOne m N)^2 ∂Q) atTop (𝓝 (2*c)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _
    (by simpa using tendsto_one_div_atTop_nhds_zero_nat.mul_const (2 * ∑' k:ℤ, |referenceCov k|))
  filter_upwards [eventually_ge_atTop 1] with m hm
  simpa [one_div] using zOne_second_bound hij hcov m (by omega)

#print axioms zZero_l2
#print axioms zOne_second_limit
#print axioms zOne_abs_on_event
end Work2.W8
