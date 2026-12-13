module

public import Work2.W9PhysicalSum
public import Work2.W9MomentMajorant

@[expose] public section

/-! From the positive strict Schwartz majorant on one broad height window to
all shifted cell moments, using Appendix B's near/far splitting. -/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Work2.Arithmetic

def centeredPhysicalMajorant (h : normalizedCounting) (m : ℕ) (a s : ℝ) : ℝ≥0∞ :=
  ∑' p : FullSigned, ENNReal.ofReal (momentWeight m (a*(fullSignedHeight h p-s)))

theorem measurable_centeredPhysicalMajorant (h : normalizedCounting) {m : ℕ} (hm : 0<m) (a : ℝ) :
    Measurable (centeredPhysicalMajorant h m a) := by
  apply Measurable.tsum
  intro p
  have hm' : Continuous (momentWeight m) := by
    simpa only [Function.comp_def,momentMajorant_apply,Complex.ofReal_re] using
      Complex.continuous_re.comp (momentMajorant m hm).continuous
  exact (hm'.comp (continuous_const.mul (continuous_const.sub continuous_id))).measurable.ennreal_ofReal

theorem physical_cell_le_shifted_majorant (h : normalizedCounting) {m : ℕ} (hm : 0<m)
    {a : ℝ} (ha : 1≤a) (s : ℝ) (j : ℤ) :
    ((scaledPhysicalCell h a s j).card : ℝ≥0∞) ≤ centeredPhysicalMajorant h m a (s+((j:ℝ)+1/2)/a) := by
  have ha' : a≠0 := by linarith
  calc
    _ = ∑ _p ∈ scaledPhysicalCell h a s j, (1:ℝ≥0∞) := by simp
    _ ≤ ∑ p ∈ scaledPhysicalCell h a s j, ENNReal.ofReal (momentWeight m (a*(fullSignedHeight h p-(s+((j:ℝ)+1/2)/a)))) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [mem_scaledPhysicalCell h ha] at hp
      have he : a*(fullSignedHeight h p-(s+((j:ℝ)+1/2)/a))=a*(fullSignedHeight h p-s)-((j:ℝ)+1/2) := by field_simp <;> ring
      rw [he, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (momentWeight_lower m hm (abs_le.mpr ⟨by linarith [hp.1],by linarith [hp.2]⟩))
    _ ≤ _ := ENNReal.sum_le_tsum _

theorem cellMoment_of_wide_majorant_far (h : normalizedCounting) {E : ℝ} (hE : 0≤E)
    (hfar : ∀ {a T s : ℝ}, 1≤a → 0<T → s∈Icc (T/2) (3*T) →
      ∀ j : ℤ, a*T/4≤|(j:ℝ)+1/2| →
        ((scaledPhysicalCell h a s j).card:ℝ) ≤ E*(1+Real.log (2+|(j:ℝ)|))) {m n : ℕ} (hm : 0<m)
    {a T C : ℝ} (ha : 1≤a) (hT : 0<T) (hC : 0≤C)
    (hM : (∫⁻ s in Ioc (T/4) (4*T), (centeredPhysicalMajorant h m a s)^n) ≤
      ENNReal.ofReal T * (ENNReal.ofReal C)^n) (j : ℤ) :
    (∫⁻ s in Ioc T (2*T), ((scaledPhysicalCell h a s j).card : ℝ≥0∞)^n) ≤
      ENNReal.ofReal T * (ENNReal.ofReal ((max C (2*E))*(1+|(j:ℝ)|)))^n := by
  let d := ((j:ℝ)+1/2)/a
  let A := (max C (2*E))*(1+|(j:ℝ)|)
  have hA : max C (2*E) ≤ A := le_mul_of_one_le_right (hC.trans (le_max_left ..)) (by linarith [abs_nonneg (j:ℝ)])
  by_cases hj : |(j:ℝ)+1/2| ≤ a*T/4
  · have hd : |d| ≤ T/4 := by
      dsimp [d];rw [abs_div,abs_of_pos (by linarith : 0<a),div_le_iff₀ (by linarith)];linarith
    have heq : (fun s : ℝ => s+d) ⁻¹' Ioc (T+d) (2*T+d) = Ioc T (2*T) := by ext s;simp
    have hs : Ioc (T+d) (2*T+d) ⊆ Ioc (T/4) (4*T) := by
      intro s hs
      exact ⟨by linarith [hs.1,(abs_le.mp hd).1],by linarith [hs.2,(abs_le.mp hd).2]⟩
    calc
      _ ≤ ∫⁻ s in Ioc T (2*T), (centeredPhysicalMajorant h m a (s+d))^n := lintegral_mono fun s => pow_le_pow_left' (physical_cell_le_shifted_majorant h hm ha s j) n
      _ = ∫⁻ s in Ioc (T+d) (2*T+d), (centeredPhysicalMajorant h m a s)^n := by
        rw [←heq];exact (measurePreserving_add_right (volume : Measure ℝ) d).setLIntegral_comp_preimage measurableSet_Ioc ((measurable_centeredPhysicalMajorant h hm a).pow_const n)
      _ ≤ _ := (lintegral_mono_set hs).trans (hM.trans (mul_le_mul_right (pow_le_pow_left' (ENNReal.ofReal_le_ofReal ((le_max_left ..).trans hA)) n) _))
  · calc
      _ ≤ ∫⁻ _s in Ioc T (2*T), (ENNReal.ofReal A)^n := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with s hs
        have hs' : s∈Icc (T/2) (3*T) := ⟨by linarith [hs.1],by linarith [hs.2]⟩
        have hb := hfar ha hT hs' j (le_of_not_ge hj)
        have hl := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<2+|(j:ℝ)|)
        have hb' : ((scaledPhysicalCell h a s j).card:ℝ) ≤ A := by
          calc
            _ ≤ (2*E)*(1+|(j:ℝ)|) := by nlinarith [mul_le_mul_of_nonneg_left hl hE,mul_nonneg hE (abs_nonneg (j:ℝ))]
            _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
        apply pow_le_pow_left' _ n
        simpa using ENNReal.ofReal_le_ofReal hb'
      _ = _ := by simp [Real.volume_Ioc,show 2*T-T=T by ring,show T*2-T=T by ring,mul_comm,A]

theorem cellMoment_of_wide_majorant (hc : PrintedZeroCount) {m n : ℕ} (hm : 0<m)
    {a T C : ℝ} (ha : 1≤a) (hT : 0<T) (hC : 0≤C)
    (hM : (∫⁻ s in Ioc (T/4) (4*T), (centeredPhysicalMajorant (normalizedCounting_of_printed hc) m a s)^n) ≤
      ENNReal.ofReal T * (ENNReal.ofReal C)^n) (j : ℤ) :
    (∫⁻ s in Ioc T (2*T), ((scaledPhysicalCell (normalizedCounting_of_printed hc) a s j).card : ℝ≥0∞)^n) ≤
      ENNReal.ofReal T * (ENNReal.ofReal ((max C 16000)*(1+|(j:ℝ)|)))^n := by
  rw [show (16000:ℝ)=2*8000 by norm_num]
  exact cellMoment_of_wide_majorant_far (normalizedCounting_of_printed hc) (E:=8000)
    (by norm_num) (fun ha hT hs j hj => physical_far_cell_bound hc ha hT hs j hj) hm ha hT hC hM j

/-- The even power supplied by the prime-moment calculation suffices for each
lower n-th cell moment. D bounds the wide-window integral divided by T. -/
theorem cellMoment_of_wide_even_far (h : normalizedCounting) {E : ℝ} (hE : 0≤E)
    (hfar : ∀ {a T s : ℝ}, 1≤a → 0<T → s∈Icc (T/2) (3*T) →
      ∀ j : ℤ, a*T/4≤|(j:ℝ)+1/2| →
        ((scaledPhysicalCell h a s j).card:ℝ) ≤ E*(1+Real.log (2+|(j:ℝ)|))) {n : ℕ} (hn : 0<n)
    {a T D : ℝ} (ha : 1≤a) (hT : 0<T) (hD : 0≤D)
    (hM : (∫⁻ s in Ioc (T/4) (4*T), (centeredPhysicalMajorant h (2*n) a s)^(2*n))
      ≤ ENNReal.ofReal T * ENNReal.ofReal D) (j : ℤ) :
    (∫⁻ s in Ioc T (2*T), ((scaledPhysicalCell h a s j).card : ℝ≥0∞)^n) ≤
      ENNReal.ofReal T * (ENNReal.ofReal ((max (4+D) (2*E))*(1+|(j:ℝ)|)))^n := by
  let Z := centeredPhysicalMajorant h (2*n) a
  have hZ := measurable_centeredPhysicalMajorant h (show 0<2*n by omega) a
  have hx (z : ℝ≥0∞) : z^n ≤ 1+z^(2*n) := by
    by_cases hz : z≤1
    · exact (pow_le_one₀ zero_le hz).trans (le_add_right le_rfl)
    · exact (pow_le_pow_right' (le_of_not_ge hz) (by omega : n≤2*n)).trans (le_add_left le_rfl)
  apply cellMoment_of_wide_majorant_far h hE hfar (show 0<2*n by omega) ha hT (by linarith) _ j
  calc
    _ ≤ ∫⁻ s in Ioc (T/4) (4*T), (1+Z s^(2*n)) := lintegral_mono fun s => hx _
    _ = ENNReal.ofReal (4*T-T/4) + ∫⁻ s in Ioc (T/4) (4*T), (Z s)^(2*n) := by
      rw [lintegral_add_left measurable_const];simp [Real.volume_Ioc]
    _ ≤ ENNReal.ofReal T * ENNReal.ofReal 4 + ENNReal.ofReal T * ENNReal.ofReal D := by
      apply add_le_add _ hM
      rw [←ENNReal.ofReal_mul hT.le]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ _ := by
      rw [←mul_add,←ENNReal.ofReal_add (by norm_num) hD]
      apply mul_le_mul_right
      apply le_self_pow₀ _ hn.ne'
      rw [←ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The even power supplied by the prime-moment calculation suffices for each
lower n-th cell moment. D bounds the wide-window integral divided by T. -/
theorem cellMoment_of_wide_even (hc : PrintedZeroCount) {n : ℕ} (hn : 0<n)
    {a T D : ℝ} (ha : 1≤a) (hT : 0<T) (hD : 0≤D)
    (hM : (∫⁻ s in Ioc (T/4) (4*T), (centeredPhysicalMajorant (normalizedCounting_of_printed hc) (2*n) a s)^(2*n))
      ≤ ENNReal.ofReal T * ENNReal.ofReal D) (j : ℤ) :
    (∫⁻ s in Ioc T (2*T), ((scaledPhysicalCell (normalizedCounting_of_printed hc) a s j).card : ℝ≥0∞)^n) ≤
      ENNReal.ofReal T * (ENNReal.ofReal ((max (4+D) 16000)*(1+|(j:ℝ)|)))^n := by
  rw [show (16000:ℝ)=2*8000 by norm_num]
  exact cellMoment_of_wide_even_far (normalizedCounting_of_printed hc) (E:=8000)
    (by norm_num) (fun ha hT hs j hj => physical_far_cell_bound hc ha hT hs j hj) hn ha hT hD hM j

/-- The single broad-window bound on the nonnegative even power of the actual
ordinate statistic implies the uniform polynomially weighted physical moment. -/
theorem uniformPhysicalMoment_of_wide_even (hc : PrintedZeroCount) {n : ℕ} (hn : 0<n)
    {D : ℝ} (hD : 0≤D)
    (hM : ∀ᶠ T : ℝ in atTop, (∫⁻ s in Ioc (T/4) (4*T),
      (centeredPhysicalMajorant (normalizedCounting_of_printed hc) (2*n) (Real.log T/(2*Real.pi)) s)^(2*n))
      ≤ ENNReal.ofReal T * ENNReal.ofReal D) :
    UniformPhysicalMoment (normalizedCounting_of_printed hc) n := by
  apply uniformPhysicalMoment_of_cell_bounds _ hn (K:=max (4+D) 16000) (by positivity)
  filter_upwards [hM,eventually_gt_atTop (0:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (2*Real.pi)] with T hMoment hT hlog
  exact cellMoment_of_wide_even hc hn ((le_div_iff₀ (by positivity)).2 (by simpa using hlog)) hT hD hMoment

#print axioms uniformPhysicalMoment_of_wide_even
#print axioms cellMoment_of_wide_even
#print axioms cellMoment_of_wide_majorant
end Work2.Arithmetic
