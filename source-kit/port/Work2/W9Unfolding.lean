module

public import Work2.ArithmeticPhysicalBase

public import Work2.W10AHWindow

@[expose] public section

/-! Comparison of the actual signed height unfolding with the linear scale of
Appendix B.2. The global estimate includes negative heights and the entire
small-height range. -/
noncomputable section
open Set
namespace Work2.Arithmetic
open W10

private theorem chord_lower_from_left {s t : ℝ} (hs : 0<s) (ht : t≤s) :
    (s-t)*(Real.log s-1) ≤ s*Real.log s - t*Real.log t := by
  rcases lt_trichotomy t 0 with hn|hz|hp
  · let b := -t
    have hb : 0<b := neg_pos.mpr hn
    have h := Real.log_le_sub_one_of_pos (div_pos hs hb)
    rw [Real.log_div hs.ne' hb.ne'] at h
    have hh := mul_le_mul_of_nonneg_right h hb.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ hb.ne',one_mul] at hh
    dsimp only [b] at hh
    rw [Real.log_neg_eq_log] at hh
    nlinarith
  · simp [hz];linarith
  · have h := Real.log_le_log hp ht
    nlinarith [mul_le_mul_of_nonneg_left h hp.le]

theorem global_unfolding {T s : ℝ} (hT : 4≤Real.log T) (htpos : 0<T)
    (hs : T≤s) (t : ℝ) :
    |physical T t s|/4 ≤ |phi t-phi s| := by
  have hsp := htpos.trans_le hs
  have hls := Real.log_le_log htpos hs
  have hpi : 0<2*Real.pi := by positivity
  have hbase : |t-s| * (Real.log T/4) ≤ |t*Real.log t - s*Real.log s| := by
    rcases le_total t s with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      have hh := chord_lower_from_left hsp h
      have h1 := mul_le_mul_of_nonneg_left (show Real.log T/4≤Real.log s-1 by linarith) (sub_nonneg.mpr h)
      linarith [neg_le_abs (t*Real.log t-s*Real.log s)]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      have hh := Real.log_le_log hsp h
      have hx := mul_le_mul_of_nonneg_left hh (hsp.le.trans h)
      have h1 := mul_le_mul_of_nonneg_left (show Real.log T/4≤Real.log s by linarith) (sub_nonneg.mpr h)
      linarith [le_abs_self (t*Real.log t-s*Real.log s)]
  unfold phi physical
  rw [←sub_div,abs_div,abs_div,abs_mul,abs_of_pos hpi,abs_of_nonneg (by linarith : 0≤Real.log T)]
  calc _ = (|t-s| * (Real.log T/4))/(2*Real.pi) := by ring
       _ ≤ _ := div_le_div_of_nonneg_right hbase hpi.le

theorem local_unfolding {T s t : ℝ} (hT : 2≤T) (hl : 0<Real.log T)
    (hs : s∈Icc T (2*T)) (ht : t∈Icc (T/2) (3*T)) :
    |(phi t-phi s)-physical T t s| ≤ (1+Real.log 3)/Real.log T*|physical T t s| := by
  have hp : 0<T := by linarith
  have hpi : 0<2*Real.pi := by positivity
  obtain ⟨z,hz,he⟩ := phi_chord (show 1≤s by linarith [hs.1]) (show 1≤t by linarith [ht.1])
  have hzl : T/2≤z := (le_min (by linarith [hs.1]) ht.1).trans hz.1
  have hzu : z≤3*T := hz.2.trans (max_le (by linarith [hs.2]) ht.2)
  have hzp : 0<z := by linarith
  have ha := Real.log_le_log (show 0<T/2 by positivity) hzl
  have hb := Real.log_le_log hzp hzu
  rw [Real.log_div hp.ne' (by norm_num)] at ha
  rw [Real.log_mul (by norm_num) hp.ne'] at hb
  have hc : |Real.log z+1-Real.log T|≤1+Real.log 3 := by
    apply abs_le.mpr
    have h2 := Real.log_le_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≤3)
    constructor <;> linarith
  rw [he,physical,show (t-s)*(Real.log z+1)/(2*Real.pi)-(t-s)*Real.log T/(2*Real.pi)
     = (t-s)*(Real.log z+1-Real.log T)/(2*Real.pi) by ring,abs_div,abs_div,abs_of_pos hpi,abs_mul,abs_mul,abs_of_pos hl]
  calc _ ≤ |t-s| * (1+Real.log 3)/(2*Real.pi) := by gcongr
       _ = _ := by field_simp <;> ring

theorem physical_sign {T s t : ℝ} (ht : 1≤t) (hs : 1≤s) (hT : 0<Real.log T) :
    0≤(phi t-phi s)*physical T t s := by
  rcases le_total s t with h|h
  · exact mul_nonneg (sub_nonneg.mpr (phi_strict.monotoneOn hs ht h))
      (div_nonneg (mul_nonneg (sub_nonneg.mpr h) hT.le) (by positivity))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (phi_strict.monotoneOn ht hs h))
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hT.le) (by positivity))

#print axioms fullSignedLocation_eq
#print axioms global_unfolding
#print axioms local_unfolding
end Work2.Arithmetic
