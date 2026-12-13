module

public import Work2.W8EnvelopeIntegral
public import Work2.W8PositiveCells
public import Mathlib.Analysis.SumIntegralComparisons

@[expose] public section

/-! Monotone radial envelopes on the integer unit cells. The index for a
negative cell is the absolute value of its endpoint closest to zero. -/
open MeasureTheory Set
namespace Work2.Cutoffs

def cellRadius : ℤ → ℕ
  | .ofNat n => n
  | .negSucc n => n

theorem radial_cell_dominates {m : ℝ → ℝ} (hm : AntitoneOn m (Ici 0))
    (j : ℤ) {x : ℝ} (hx : x∈Ico (j:ℝ) (j+1)) : m |x| ≤ m (cellRadius j) := by
  apply hm (a := (cellRadius j : ℝ)) (b := |x|)
  · change (0 : ℝ) ≤ ((cellRadius j : ℕ) : ℝ)
    positivity
  · exact abs_nonneg x
  cases j with
  | ofNat n =>
    exact hx.1.trans (le_abs_self _)
  | negSucc n =>
    change (n:ℝ) ≤ |x|
    have h := hx.2
    simp only [Int.cast_negSucc,Nat.cast_succ] at h
    linarith [neg_abs_le x]

theorem radial_cell_summable {m : ℝ → ℝ} (hm : AntitoneOn m (Ici 0)) (hn : ∀ x, 0≤m x)
    (hi : IntegrableOn m (Ioi 0)) :
    Summable (fun j : ℤ => m (cellRadius j)) ∧
      (∑' j : ℤ, m (cellRadius j)) ≤ 2*(m 0+∫ x in Ioi (0:ℝ), m x) := by
  have hb (n : ℕ) : (∑ k ∈ Finset.range n, m ((k+1:ℕ):ℝ)) ≤ ∫ x in Ioi (0:ℝ), m x := by
    have h := (hm.mono (Icc_subset_Ici_self : Icc (0:ℝ) (0+n) ⊆ Ici 0)).sum_le_integral (a:=n)
    simp only [zero_add,intervalIntegral.integral_of_le (Nat.cast_nonneg n)] at h
    apply h.trans
    exact setIntegral_mono_set hi (ae_of_all _ hn) (ae_of_all _ (fun x hx => hx.1))
  let f (n : ℕ) := m (n:ℝ)
  have hs : Summable (fun i : ℕ => f (i+1)) := summable_of_sum_range_le (fun _ => hn _) hb
  have hf : Summable f := (summable_nat_add_iff 1).1 hs
  have hsum : (∑' n, f n) ≤ m 0 + ∫ x in Ioi (0:ℝ), m x := by
    rw [hf.tsum_eq_zero_add]
    simpa [f] using! add_le_add_right (hs.tsum_le_of_sum_range_le hb) (m 0)
  have hZ : HasSum (fun j : ℤ => m (cellRadius j)) ((∑' n, f n)+(∑' n, f n)) :=
    HasSum.of_nat_of_neg_add_one hf.hasSum hf.hasSum
  exact ⟨hZ.summable,hZ.tsum_eq.le.trans (by linarith)⟩

theorem envelope_max {γ : ℝ} (hp : 0<γ) (x : ℝ) :
    envelope γ x=(max 1 |x|)⁻¹*((max 1 (γ*|x|))^2)⁻¹ := by
  by_cases hx : x=0
  · simp [hx,envelope]
  have hxp := abs_pos.mpr hx
  have hgp := mul_pos hp hxp
  have h (y : ℝ) (hy : 0<y) : min 1 y⁻¹=(max 1 y)⁻¹ := by
    rcases le_total 1 y with hl|hl
    · rw [max_eq_right hl,min_eq_right ((inv_le_one₀ hy).2 hl)]
    · rw [max_eq_left hl,min_eq_left ((one_le_inv₀ hy).2 hl),inv_one]
  have hsq : max 1 ((γ*|x|)^2)=(max 1 (γ*|x|))^2 := by
    rcases le_total 1 (γ*|x|) with hl|hl
    · rw [max_eq_right hl,max_eq_right (one_le_pow₀ hl)]
    · rw [max_eq_left hl,max_eq_left (pow_le_one₀ hgp.le hl),one_pow]
  rw [envelope,if_neg hx,abs_mul,abs_of_pos hp,h _ hxp,h _ (by positivity),hsq]

theorem envelope_antitone {γ : ℝ} (hp : 0<γ) : AntitoneOn (envelope γ) (Ici 0) := by
  intro x hx y hy hxy
  simp only [envelope_max hp,abs_of_nonneg (show 0≤x from hx),abs_of_nonneg (show 0≤y from hy)]
  have h₁ : 0<max 1 x := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h₂ : 0<max 1 (γ*x) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  apply mul_le_mul (inv_anti₀ h₁ (max_le_max_left _ hxy))
    (inv_anti₀ (sq_pos_of_pos h₂) (pow_le_pow_left₀ h₂.le (max_le_max_left _ (mul_le_mul_of_nonneg_left hxy hp.le)) _))
    (by positivity) (by positivity)

theorem envelope_cell_sum {γ : ℝ} (hp : 0<γ) (hu : γ<1) :
    Summable (fun j : ℤ => envelope γ (cellRadius j)) ∧
      (∑' j : ℤ, envelope γ (cellRadius j)) ≤ 5+2*Real.log (1/γ) := by
  have h := radial_cell_summable (envelope_antitone hp) (envelope_nonneg γ) (envelope_integrable hp hu).integrableOn
  have he (x : ℝ) : envelope γ |x|=envelope γ x := by
    rcases le_total 0 x with hl|hl
    · rw [abs_of_nonneg hl]
    · rw [abs_of_nonpos hl,envelope_even]
  have hI := integral_comp_abs (f:=envelope γ)
  simp only [he,envelope_integral hp hu] at hI
  have h0 : envelope γ 0=1 := by simp [envelope]
  rw [h0] at h
  exact ⟨h.1,by linarith [h.2]⟩

#print axioms radial_cell_summable
#print axioms envelope_cell_sum
end Work2.Cutoffs
