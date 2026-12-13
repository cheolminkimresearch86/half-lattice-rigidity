module

public import Work2.W8RationalAccuracy
public import Work2.W8TripleParameters

@[expose] public section

/-! Primitive integer and rational data for the common seventeen-test family. -/
namespace Work2.W8
open Quantitative

def accuracyQ (t : ℚ) : ℚ := t^8/10^18
def upperLQ (t : ℚ) : ℚ := 10^4/t^2
def envelopeQ (t : ℚ) : ℚ := 40000*(7*(max 1 (6*upperLQ t))^8)^4
def windowTaperQ (t : ℚ) : ℚ := min (t/2) (accuracyQ t/envelopeQ t)
def tripleAccuracyIndex (t : ℚ) : ℕ := ⌈(accuracyQ t)⁻¹⌉₊

theorem accuracy_cast (t : ℚ) : (accuracyQ t : ℝ)=familyAccuracy t := by
  unfold accuracyQ familyAccuracy;push_cast;rfl

theorem upperL_spec {t : ℚ} (ht : 0<t) (hu : t≤1) : Lscale t ≤ (upperLQ t:ℝ) := by
  have ht' : 0<(t:ℝ) := by exact_mod_cast ht
  have h := Real.rpow_le_rpow_of_exponent_ge ht' (show (t:ℝ)≤1 by exact_mod_cast hu) (show (-2:ℝ)≤ -(9/8:ℝ) by norm_num)
  rw [Real.rpow_neg ht'.le (2:ℝ),Real.rpow_two] at h
  have H := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 10^4)
  simpa only [Lscale,upperLQ,Rat.cast_mul,Rat.cast_inv,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,div_eq_mul_inv] using! H

theorem envelopeQ_pos {t : ℚ} : 0<envelopeQ t := by
  have : 0<(max 1 (6*upperLQ t)) := zero_lt_one.trans_le (le_max_left _ _)
  unfold envelopeQ;positivity

theorem windowTaperQ_pos {t : ℚ} (ht : 0<t) : 0<windowTaperQ t :=
  lt_min (by positivity) (div_pos (by unfold accuracyQ;positivity) envelopeQ_pos)

theorem windowTaperQ_band (t : ℚ) : (windowTaperQ t:ℝ)≤(t:ℝ)/2 := by
  exact_mod_cast (min_le_left _ _ : windowTaperQ t≤t/2)

theorem windowTaperQ_error {t : ℚ} (ht : 0<t) (hu : t≤1) {n : ℕ} (hn : n≤4) {C : ℝ} (hp : 0≤C) (hC : C≤2) :
    |(windowTaperQ t:ℝ)| * taperConstant n (5^n) C (Lscale t) ≤ (accuracyQ t:ℝ) := by
  have ht' : 0<(t:ℝ) := by exact_mod_cast ht
  have hL : 0<Lscale t := by unfold Lscale;positivity
  have hUL := upperL_spec ht hu
  let Z : ℝ := 7*(max 1 (6*(upperLQ t:ℝ)))^8
  have hZ : 1≤Z := by
    have hW : 1≤max (1:ℝ) (6*(upperLQ t:ℝ)) := le_max_left _ _
    dsimp [Z];linarith [one_le_pow₀ hW (n:=8)]
  have hE : taperConstant n (5^n) C (Lscale t) ≤ (envelopeQ t:ℝ) := by
    have A : 0 ≤ 7*(max 1 (6*Lscale t))^8 := by positivity
    have B : 7*(max 1 (6*Lscale t))^8 ≤ Z := by dsimp [Z];gcongr
    have hpB : (7*(max 1 (6*Lscale t))^8)^n ≤ Z^4 :=
      (pow_le_pow_left₀ A B n).trans (pow_le_pow_right₀ hZ hn)
    have h5 : (5:ℝ)^n≤625 := (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤5) hn).trans_eq (by norm_num)
    have hn' : (n:ℝ)≤4 := by exact_mod_cast hn
    have E : (envelopeQ t:ℝ) = 40000*Z^4 := by unfold envelopeQ Z;push_cast;rfl
    rw [E,taperConstant]
    calc
      _ ≤ 8*4*2*625*(Z^4) := by gcongr
      _ = _ := by ring
  have hT := windowTaperQ_pos ht
  have hEc : 0<(envelopeQ t:ℝ) := by exact_mod_cast (envelopeQ_pos (t:=t))
  rw [abs_of_pos (by exact_mod_cast hT)]
  apply (mul_le_mul_of_nonneg_left hE (by exact_mod_cast hT.le)).trans
  apply (le_div_iff₀ hEc).mp
  exact_mod_cast (min_le_right _ _ : windowTaperQ t≤accuracyQ t/envelopeQ t)

theorem tripleAccuracyIndex_spec {t : ℚ} (ht : 0<t) :
    1/((tripleAccuracyIndex t:ℝ)+1) ≤ (accuracyQ t:ℝ) := by
  have ep : 0<accuracyQ t := by unfold accuracyQ;positivity
  have hi : (accuracyQ t)⁻¹ ≤ (tripleAccuracyIndex t : ℚ) := Nat.le_ceil _
  have hi' : ((accuracyQ t:ℝ))⁻¹ ≤ (tripleAccuracyIndex t:ℝ) := by exact_mod_cast hi
  have ep' : 0<(accuracyQ t:ℝ) := by exact_mod_cast ep
  rw [one_div,inv_le_comm₀ (by positivity) ep']
  linarith

#print axioms windowTaperQ_error
#print axioms tripleAccuracyIndex_spec
end Work2.W8
