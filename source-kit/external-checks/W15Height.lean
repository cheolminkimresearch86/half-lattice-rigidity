module

public import W15Code

@[expose] public section

/-! Exact scheduling inequalities. All large powers stay symbolic. -/
namespace Work2.Arithmetic.Rate

theorem eighth_share {u τ R : ℝ} (ht : 0<τ) (hr : 0≤R) (hu : u≤τ/(8*(R+1))) :
    u*R≤τ/8 := by
  refine (mul_le_mul_of_nonneg_right hu hr).trans ?_
  have hh := div_mul_cancel₀ τ (by positivity : 8*(R+1)≠0)
  have hp : 0<τ/(8*(R+1)) := by positivity
  linarith only [hh,hp]

theorem schedule {K M τ : ℚ} (hk : 1≤K) (hm : 1≤M) (ht : 0<τ) :
    0 < (alpha K M τ:ℝ) ∧ 0 < (width K M τ:ℝ) ∧ (width K M τ:ℝ) ≤ 1/4 ∧
    (alpha K M τ:ℝ) * ((K:ℝ)*M)^8 ≤ (τ:ℝ)/8 ∧
    ((alpha K M τ:ℝ)⁻¹ + ((K:ℝ)*M)^4)*(width K M τ:ℝ) ≤ (τ:ℝ)/8 := by
  have hτ : 0<(τ:ℝ) := by exact_mod_cast ht
  have ha : 0 < alpha K M τ := by unfold alpha square;positivity
  have ha' : 0 < (alpha K M τ:ℝ) := by exact_mod_cast ha
  have he : 0 < width K M τ := by unfold width rough;positivity
  have he' : width K M τ ≤ 1/4 := min_le_left _ _
  refine ⟨ha',by exact_mod_cast he,by simpa using (Rat.cast_le (K:=ℝ)).mpr he',?_,?_⟩
  · apply eighth_share hτ (by positivity)
    unfold alpha square
    push_cast
    exact le_rfl
  · rw [mul_comm]
    apply eighth_share hτ (by positivity)
    unfold width rough
    push_cast
    exact min_le_right _ _

private theorem cost_share {Y τ : ℚ} (ht : 0<τ) {x : ℝ} (hx : 0<x)
    (h : (⌈8*Y/τ⌉₊:ℝ)≤x) : (Y:ℝ)/x≤(τ:ℝ)/8 := by
  have hτ : 0<(τ:ℝ) := by exact_mod_cast ht
  have hc := (Rat.cast_le (K:=ℝ)).mpr (Nat.le_ceil (8*Y/τ))
  push_cast at hc
  rw [div_le_iff₀ hx]
  linarith only [(div_le_iff₀ hτ).mp (hc.trans h)]

theorem height_spec {τ L B : ℚ} (hτ : 0<τ) {T : ℝ} (ht : (height τ L B:ℝ)≤T) :
    (3:ℝ)^8 ≤ T ∧ (L:ℝ)/Real.log T ≤ (τ:ℝ)/8 ∧ (B:ℝ)/T ≤ (τ:ℝ)/8 := by
  unfold height at ht
  rw [Nat.cast_max,Nat.cast_max,max_le_iff,max_le_iff] at ht
  obtain ⟨ha,hb,hc⟩ := ht
  rw [Nat.cast_pow,Nat.cast_ofNat] at ha hb
  obtain ⟨ht',hl⟩ := large_height ha
  refine ⟨ha,cost_share hτ (zero_lt_one.trans_le hl) ?_,cost_share hτ (zero_lt_one.trans ht') hc⟩
  have hx := Real.log_le_log (by positivity) hb
  rw [Real.log_pow] at hx
  have h3 : 1≤Real.log 3 :=
    (Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le
  exact (le_mul_of_one_le_right (by positivity) h3).trans hx

theorem budget_one (D : ℕ) : 1 ≤ budget D :=
  le_add_of_nonneg_right (Cutoffs.decayBudgetQ_nonneg _ _)
theorem tol_spec {m : ℕ} (hm : 0<m) :
    0<tol m ∧ (occLoss:ℝ)*(tol m:ℝ) = 1/(m:ℝ) := by
  have ho : 0<occLoss := by unfold occLoss; positivity
  unfold tol
  constructor
  · positivity
  push_cast
  field_simp

#print axioms schedule
#print axioms height_spec
#print axioms tol_spec
end Work2.Arithmetic.Rate
