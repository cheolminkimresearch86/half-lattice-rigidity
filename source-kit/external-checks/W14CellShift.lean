module

public import W14CellCounts
public import Work2.W9PhysicalCellMoments

@[expose] public section

/-! Translate a single centered physical count estimate to all integer cells.
For a nearby translate, only the part leaving the original interval needs
the pointwise logarithmic estimate. -/
open Set MeasureTheory
open scoped ENNReal
namespace Work2.Arithmetic.CountBridge
open Work2.Arithmetic

private theorem shifted_loss (T d : ℝ) :
    volume (Ioc (T+d) (2*T+d) \ Ioc T (2*T)) ≤ ENNReal.ofReal |d| := by
  by_cases hd : 0≤d
  · have h : Ioc (T+d) (2*T+d) \ Ioc T (2*T) ⊆ Ioc (2*T) (2*T+d) := by
      intro s hs
      exact ⟨lt_of_not_ge (fun he => hs.2 ⟨by linarith [hs.1.1],he⟩),hs.1.2⟩
    exact (measure_mono h).trans_eq (by rw [Real.volume_Ioc,add_sub_cancel_left,abs_of_nonneg hd])
  · have h : Ioc (T+d) (2*T+d) \ Ioc T (2*T) ⊆ Ioc (T+d) T := by
      intro s hs
      exact ⟨hs.1.1, le_of_not_gt (fun he => hs.2 ⟨he,by linarith [hs.1.2]⟩)⟩
    exact (measure_mono h).trans_eq (by rw [Real.volume_Ioc,abs_of_neg (lt_of_not_ge hd),
      show T-(T+d) = -d by ring])

private theorem cell_scalar {T C K z : ℝ} {n : ℕ} (hn : 1≤n)
    (ht : 2≤T) (hc : 0≤C) (hk : 0≤K) (hz : 0≤z) :
    T*K^n+(C*Real.log T)^n*z ≤ T*((K+C*(n.factorial:ℝ))*(1+z))^n := by
  have hp : 0<T := by linarith
  have hf : 1 ≤ (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hl := Real.pow_div_factorial_le_exp (Real.log T) (Real.log_nonneg (by linarith)) n
  rw [Real.exp_log hp,div_le_iff₀ (by positivity)] at hl
  have hz' : z ≤  (1+z)^n := le_trans (by linarith : z ≤ 1+z) (le_self_pow₀ (by linarith) (Nat.ne_of_gt hn))
  have hf' := le_self_pow₀ hf (Nat.ne_of_gt hn)
  have h1 : K^n ≤ (K*(1+z))^n :=
    pow_le_pow_left₀ hk (le_mul_of_one_le_right hk (by linarith)) n
  have h2 : (C*Real.log T)^n*z ≤ T*((C*(n.factorial:ℝ))*(1+z))^n := by
    rw [mul_pow]
    calc
      _ ≤ C^n * (T*(n.factorial:ℝ)^n) * (1+z)^n := by
        apply mul_le_mul _ hz' hz (by positivity)
        exact mul_le_mul_of_nonneg_left (hl.trans (mul_le_mul_of_nonneg_left hf' hp.le)) (by positivity)
      _ = _ := by rw [mul_pow,mul_pow];ring
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 hp.le) h2).trans ?_
  rw [←mul_add,add_mul]
  exact mul_le_mul_of_nonneg_left (pow_add_pow_le (by positivity) (by positivity) (Nat.ne_of_gt hn)) hp.le

theorem shifted_cell_moment (h : normalizedCounting) {a T C K : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (ha : 1≤a) (hT : 2≤T) (hC : 0≤C) (hK : 0≤K)
    (hM : (∫⁻ s in Ioc T (2*T), ((scaledPhysicalCell h a s 0).card : ℝ≥0∞)^n) ≤
      ENNReal.ofReal T * (ENNReal.ofReal K)^n)
    (hnear : ∀ s ∈ Ioc T (2*T), ∀ j : ℤ, |(j:ℝ)| ≤ T →
      ((scaledPhysicalCell h a s j).card:ℝ) ≤ C*Real.log T)
    (hfar : ∀ s ∈ Ioc T (2*T), ∀ j : ℤ, T ≤ |(j:ℝ)| →
      ((scaledPhysicalCell h a s j).card:ℝ) ≤ C*(1+|(j:ℝ)|)) (j : ℤ) :
    (∫⁻ s in Ioc T (2*T), ((scaledPhysicalCell h a s j).card : ℝ≥0∞)^n) ≤
      ENNReal.ofReal T * (ENNReal.ofReal ((K+C*(n.factorial:ℝ))*(1+|(j:ℝ)|)))^n := by
  have ht : 0<T := by linarith
  have hf : 1 ≤ (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  by_cases hj : |(j:ℝ)| ≤ T
  · let d := (j:ℝ)/a
    let J := Ioc (T+d) (2*T+d)
    let I := Ioc T (2*T)
    let f := fun s => ((scaledPhysicalCell h a s 0).card : ℝ≥0∞)^n
    have hd : |d| ≤ |(j:ℝ)| := by
      rw [show d=(j:ℝ)/a from rfl,abs_div,abs_of_pos (by linarith : 0<a)]
      exact div_le_self (abs_nonneg _) ha
    have he (s : ℝ) : scaledPhysicalCell h a s j = scaledPhysicalCell h a (s+d) 0 := by
      ext p
      rw [mem_scaledPhysicalCell h ha,mem_scaledPhysicalCell h ha,
        show a*(fullSignedHeight h p-(s+d))=a*(fullSignedHeight h p-s)-(j:ℝ) by
          dsimp [d];have : a≠0 := by linarith
          field_simp;ring]
      simp only [mem_Ico, Int.cast_zero, zero_add]
      constructor <;> intro h' <;> constructor <;> linarith [h'.1,h'.2]
    have heq : (fun s : ℝ => s+d) ⁻¹' J = I := by ext s;simp [J,I]
    have hg : (∫⁻ s in J \ I, f s) ≤ (ENNReal.ofReal (C*Real.log T))^n * ENNReal.ofReal |(j:ℝ)| := by
      calc
        _ ≤ ∫⁻ _s in J \ I, (ENNReal.ofReal (C*Real.log T))^n := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc.diff measurableSet_Ioc)] with s hs
          have hsj : s-d ∈ I := ⟨by linarith [hs.1.1],by linarith [hs.1.2]⟩
          have hb := hnear (s-d) hsj j hj
          rw [he,sub_add_cancel] at hb
          apply pow_le_pow_left' _ n
          simpa using ENNReal.ofReal_le_ofReal hb
        _ ≤ _ := by
          rw [setLIntegral_const]
          exact mul_le_mul_right ((shifted_loss T d).trans (ENNReal.ofReal_le_ofReal hd)) _
    have hsub : J ⊆ I ∪ (J \ I) := by grind
    have hl : 0≤Real.log T := Real.log_nonneg (by linarith)
    calc
      _ = ∫⁻ s in J, f s := by
        simp_rw [he]
        change (∫⁻ s in I, f (s+d)) = _
        rw [←heq]
        exact (measurePreserving_add_right (volume : Measure ℝ) d).setLIntegral_comp_preimage_emb
          (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding f J
      _ ≤ ∫⁻ s in I ∪ (J \ I), f s := lintegral_mono_set hsub
      _ ≤ _ := (lintegral_union_le f _ _).trans ((add_le_add hM hg).trans (by
          have H := ENNReal.ofReal_le_ofReal (cell_scalar hn hT hC hK (abs_nonneg (j:ℝ)))
          simpa only [ENNReal.ofReal_add (by positivity : 0≤T*K^n)
            (by positivity : 0≤(C*Real.log T)^n*|(j:ℝ)|),
            ENNReal.ofReal_mul ht.le,ENNReal.ofReal_mul (by positivity : 0≤(C*Real.log T)^n),
            ENNReal.ofReal_pow hK,ENNReal.ofReal_pow (by positivity : 0≤C*Real.log T),
            ENNReal.ofReal_pow (by positivity : 0≤(K+C*(n.factorial:ℝ))*(1+|(j:ℝ)|))] using H))
  · let A := (K+C*(n.factorial:ℝ))*(1+|(j:ℝ)|)
    calc
      _ ≤ ∫⁻ _s in Ioc T (2*T), (ENNReal.ofReal A)^n := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with s hs
        have hm : C*(1+|(j:ℝ)|) ≤ A :=
          mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        apply pow_le_pow_left' _ n
        simpa using ENNReal.ofReal_le_ofReal ((hfar s hs j (le_of_not_ge hj)).trans hm)
      _ = _ := by rw [setLIntegral_const,Real.volume_Ioc,show 2*T-T=T by ring,mul_comm]

theorem actual_shifted_cell_moment (rh : RiemannHypothesis) {a T K : ℝ} {n : ℕ}
    (hn : 1≤n) (ha : 1≤a) (hT : 2≤T) (hl : 1≤Real.log T) (hK : 0≤K)
    (hM : (∫⁻ s in Ioc T (2*T),
      ((scaledPhysicalCell (actual_normalizedCounting rh) a s 0).card : ℝ≥0∞)^n) ≤
      ENNReal.ofReal T * (ENNReal.ofReal K)^n) (j : ℤ) :
    (∫⁻ s in Ioc T (2*T),
      ((scaledPhysicalCell (actual_normalizedCounting rh) a s j).card : ℝ≥0∞)^n) ≤
      ENNReal.ofReal T *
        (ENNReal.ofReal ((K+10000000000000*(n.factorial:ℝ))*(1+|(j:ℝ)|)))^n := by
  have hwide : Ioc T (2*T) ⊆ Ioc (T/2) (3*T) := by
    intro s hs
    exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  exact shifted_cell_moment _ hn ha hT (by norm_num) hK hM
    (fun s hs j => explicit_scaled_cells_near rh ha (by linarith) (hwide hs) j hl)
    (fun s hs j => explicit_scaled_cells_far rh ha (by linarith) (hwide hs) j) j

#print axioms shifted_cell_moment
#print axioms actual_shifted_cell_moment
end Work2.Arithmetic.CountBridge
