module

public import Work2.QuantitativeTarget

@[expose] public section

/-! Absorption of the five error terms following (qAerrors). The change
of variables t = s^16 keeps the calculation polynomial. -/
namespace Work2.W8
open Quantitative
noncomputable section
private theorem log_power {s : ℝ} (hs : 0<s) (k : ℕ) :
    Real.log (1/s^16) * s^k ≤ (16:ℝ)/k*(1-s^k) ∨ k=0 := by
  by_cases hk : k=0
  · exact Or.inr hk
  left
  have hk' : 0<(k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hp := Real.log_le_sub_one_of_pos (inv_pos.mpr (pow_pos hs k))
  rw [Real.log_inv, Real.log_pow] at hp
  rw [one_div, Real.log_inv, Real.log_pow]
  have hh := mul_le_mul_of_nonneg_right hp (pow_nonneg hs.le k)
  rw [sub_mul,inv_mul_cancel₀ (pow_ne_zero _ hs.ne'),one_mul] at hh
  apply (le_div_iff₀ hk').2
    (show (-(16*(Real.log s))*s^k)*(k:ℝ) ≤ 16*(1-s^k) by nlinarith) |> fun h => by
      convert h using 1 <;> ring

set_option maxHeartbeats 800000 in
private theorem budget_poly {s A J Tv D δ e₃ p M : ℝ}
    (hs : 0<s) (hs' : s≤1) (hm : M=(10:ℝ)^24/s^64)
    (hd : δ ≤ (1/10^24)*s^64) (hδ : 0≤δ)
    (hD : D ≤ 2*((1/10^24)*s^64)^2) (hD0 : 0≤D)
    (hA : A≤100) (hJ : J≤50*(5+2*Real.log (1/s^16)))
    (hTv : Tv≤0.002*s^21) (hTv0 : 0≤Tv)
    (h3 : e₃ ≤ 4000000*(δ+Real.sqrt D+(2+Real.log M)/M) + s^16/(5120*(160000/s^21)^2))
    (ha : A ≤ 5/16*p+42*s^16+200*δ/(10000/s^18)+4*δ*J+2*(A+J)*Tv+
      1200*Real.sqrt (2*(160000/s^21)*D)+5120*(160000/s^21)^2*e₃) :
    A ≤ 5/16*p+50*s^16 := by
  let x := Real.log (1/s^16)
  have hx : 0≤x := Real.log_nonneg ((one_le_div (pow_pos hs _)).2 (pow_le_one₀ hs.le hs'))
  have hp {m n : ℕ} (h : m≤n) : s^n≤s^m := pow_le_pow_of_le_one hs.le hs' h
  have h5 := (log_power hs 5).resolve_right (by decide)
  have h6 := (log_power hs 6).resolve_right (by decide)
  change x*s^5 ≤ _ at h5
  change x*s^6 ≤ _ at h6
  have hmInv : M⁻¹=(1/10^24)*s^64 := by rw [hm];field_simp
  have hmLog : Real.log M ≤ 216+4*x := by
    rw [hm,Real.log_div (by norm_num) (pow_ne_zero _ hs.ne'),Real.log_pow,Real.log_pow]
    dsimp [x];rw [one_div,Real.log_inv,Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)
    norm_num1 at *
    linarith only [this]
  have hsqrt : Real.sqrt D ≤ 2*((1/10^24)*s^64) := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · nlinarith [sq_nonneg ((1/10^24)*s^64)]
  have hde : 200*δ/(10000/s^18) ≤ s^16 := by
    rw [div_div_eq_mul_div]
    have hh := mul_le_mul_of_nonneg_right hd (pow_nonneg hs.le 18)
    have he : s^64*s^18=s^82 := by ring
    rw [mul_assoc,he] at hh
    linarith only [hh,hp (m:=16) (n:=82) (by decide),pow_nonneg hs.le 16]
  have hje : 4*δ*J ≤ s^16 := by
    have hb := (mul_le_mul_of_nonneg_left hJ hδ).trans (mul_le_mul_of_nonneg_right hd (show 0≤50*(5+2*x) by positivity))
    change _ ≤ 50*(5+2*x) at hJ
    have ha5 : s^64 ≤ s^16*s^5 := by rw [←pow_add];exact hp (by decide)
    have hsmall := mul_le_mul_of_nonneg_right ha5 (show 0 ≤ 5+2*x by positivity)
    have hlog : s^5*(5+2*x) ≤ 7 := by nlinarith [(show s^5≤1 from pow_le_one₀ hs.le hs')]
    have hmul := mul_le_mul_of_nonneg_left hlog (pow_nonneg hs.le 16)
    change _ ≤ (1/10^24*s^64)*(50*(5+2*x)) at hb
    nlinarith [mul_assoc (s^16) (s^5) (5+2*x),pow_nonneg hs.le 16]
  have htail : 2*(A+J)*Tv ≤ 2*s^16 := by
    change _ ≤ 50*(5+2*x) at hJ
    have hb := mul_le_mul (show A+J≤50*(7+2*x) by linarith) hTv hTv0 (by positivity)
    have hlog : (7+2*x)*s^5 ≤ 7 := by nlinarith [(show s^5≤1 from pow_le_one₀ hs.le hs')]
    have hh := mul_le_mul_of_nonneg_right hlog (pow_nonneg hs.le 16)
    rw [show s^21=s^5*s^16 by ring] at hb
    nlinarith [pow_nonneg hs.le 16]
  have hbad : 1200*Real.sqrt (2*(160000/s^21)*D) ≤ s^16 := by
    have hh : Real.sqrt (2*(160000/s^21)*D) ≤ 800*(1/10^24)*s^43 := by
      apply (Real.sqrt_le_iff).2
      refine ⟨by positivity,?_⟩
      have hb := mul_le_mul_of_nonneg_left hD (show 0≤2*(160000/s^21) by positivity)
      apply hb.trans
      calc
        _ = (640000/(10:ℝ)^48)*s^107 := by field_simp; ring
        _ ≤ (640000/(10:ℝ)^48)*s^86 := mul_le_mul_of_nonneg_left (hp (by decide)) (by norm_num)
        _ = _ := by ring
    linarith only [hh,hp (m:=16) (n:=43) (by decide),pow_nonneg hs.le 16]
  have htriple : 5120*(160000/s^21)^2*e₃ ≤ 2*s^16 := by
    have hb : δ+Real.sqrt D+(2+Real.log M)/M ≤ (1/10^24)*s^64*(221+4*x) := by
      rw [div_eq_mul_inv,hmInv]
      have hh := mul_le_mul_of_nonneg_right hmLog (show 0≤1/10^24*s^64 by positivity)
      nlinarith only [hh,hd,hsqrt]
    have he := mul_le_mul_of_nonneg_left (h3.trans
      (show _ ≤ 4000000*((1/10^24)*s^64*(221+4*x))+s^16/(5120*(160000/s^21)^2) by linarith))
      (show 0≤5120*(160000/s^21)^2 by positivity)
    apply he.trans
    have hlog : (221+4*x)*s^6 ≤ 240 := by nlinarith [(show s^6≤1 from pow_le_one₀ hs.le hs')]
    have hh := mul_le_mul_of_nonneg_right hlog (pow_nonneg hs.le 16)
    calc
      _ = s^16 + (0.000524288 : ℝ)*((221+4*x)*s^6*s^16) := by field_simp; ring
      _ ≤ _ := by linarith [pow_nonneg hs.le 16]
  linarith only [ha,hde,hje,htail,hbad,htriple,pow_nonneg hs.le 16]

theorem upper_budget {M δ A J Tv D e₃ p : ℝ} (hM : 0<M)
    (ht' : scale M ≤ 1) (hd : δ≤M⁻¹) (hδ : 0≤δ)
    (hD : D≤2*(M⁻¹)^2) (hD0 : 0≤D) (hA : A≤100)
    (hJ : J≤50*(5+2*Real.log (1/(scale M))))
    (hTv : Tv≤0.002*(scale M)^(21/16:ℝ)) (hTv0 : 0≤Tv)
    (h3 : e₃≤4000000*(δ+Real.sqrt D+(2+Real.log M)/M)+scale M/(5120*(Rscale (scale M))^2))
    (ha : A ≤ 5/16*p+42*scale M+200*δ/(Lscale (scale M))+4*δ*J+2*(A+J)*Tv+
      1200*Real.sqrt (2*(Rscale (scale M))*D)+5120*(Rscale (scale M))^2*e₃) :
    A ≤ 5/16*p+50*scale M := by
  let t := scale M
  let s := t^(1/16:ℝ)
  have ht : 0<t := scale_pos hM
  have hs : 0<s := Real.rpow_pos_of_pos ht _
  have hsmall : s≤1 := Real.rpow_le_one ht.le ht' (by norm_num)
  have hpow (k : ℕ) : s^k = t^((k:ℝ)/16) := by
    dsimp [s]
    rw [←Real.rpow_natCast,←Real.rpow_mul ht.le]
    congr 1
    ring
  have he : s^16=t := by rw [hpow];norm_num
  have hM' : M=(10:ℝ)^24/s^64 := by
    apply (eq_div_iff (pow_ne_zero _ hs.ne')).2
    have h := scale_fourth hM
    change t^4*M=_ at h
    rw [←he] at h
    nlinarith only [h]
  have hi : M⁻¹=(1/10^24)*s^64 := by rw [hM'];field_simp
  have hL : Lscale t=10000/s^18 := by
    rw [Lscale,hpow,Real.rpow_neg ht.le];norm_num [div_eq_mul_inv]
  have hR : Rscale t=160000/s^21 := by
    have h3s : s^3=t^(3/16:ℝ) := by simpa only [Nat.cast_ofNat] using hpow 3
    rw [Rscale,hL,Real.rpow_neg ht.le,←h3s]
    field_simp; ring
  change A ≤ 5/16*p+50*t
  rw [←he]
  apply budget_poly hs hsmall hM' (hd.trans_eq hi) hδ (by simpa only [hi] using hD) hD0 hA
  · simpa only [he,t] using hJ
  · simpa only [hpow,t,Nat.cast_ofNat] using hTv
  · exact hTv0
  · simpa only [he,←hR,t] using h3
  · simpa only [he,←hL,←hR,t] using ha

#print axioms upper_budget
end
end Work2.W8
