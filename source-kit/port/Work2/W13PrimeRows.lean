module

public import Work2.PrimeBlockFactor
public import Work2.PrimeGroupWeight

@[expose] public section

/-! Quantitative suppression of actual same-prime rows with three or more
labels. The individual mode cutoffs and complex coefficients are retained. -/
noncomputable section
open Finset Classical
namespace Work2.Arithmetic

abbrev ActualPrimeModes {r : ℕ} (T : ℝ) (b : Fin r → ℝ) := ∀ i, PrimeMode T (b i)
def actualPrimeTerm {r : ℕ} (T : ℝ) (b : Fin r→ℝ) (G : Fin r→ℝ→ℂ) (q : ActualPrimeModes T b) :=
  ∏ i,modeCoefficient T (b i) (G i) (q i)

abbrev ActivePrimeTuple {r : ℕ} (T : ℝ) (b : Fin r→ℝ) (G : Fin r→ℝ→ℂ) (p : ℕ) :=
  {q : ActualPrimeModes T b // localValid T b p q ∧ actualPrimeTerm T b G q ≠ 0}

/-- A nonzero term in a local row has a unique possible prime name, and
the common sign exponent is bounded by the sum of the original cutoffs. -/
theorem active_prime_data {r : ℕ} {T : ℝ} {b : Fin r→ℝ} {G : Fin r→ℝ→ℂ} {p : ℕ}
    (q : ActivePrimeTuple T b G p) :
    ∃ S ≤ maxMode T b, ∃ c : BalancedChoice r S, ∀ i,
      (c.val i).1=(q.val i).1 ∧ p^(c.val i).2=modeInteger (q.val i) := by
  obtain ⟨P,e,hP,he,hm,hb⟩ := mode_prime_groups q.val q.property.2 q.property.1.2
  have hname (i) : P i=p := by
    have h := q.property.1.1 i
    rw [modePrime,←hm,Nat.pow_minFac (he i).ne',(hP i).minFac_eq] at h
    exact h
  let S := ∑ i, if (q.val i).1=true then e i else 0
  have side (d : Bool) : (∑ i ∈ univ.filter (fun i => (q.val i).1=d ∧ P i=p),e i)=
      ∑ i,if (q.val i).1=d then e i else 0 := by simp [sum_filter,hname]
  have eq := hb p
  rw [side,side] at eq
  have hcut (i : Fin r) : e i ≤ ⌊T^(b i)⌋₊ := by
    have hpow : e i < (P i)^(e i) := Nat.lt_pow_self (hP i).one_lt
    rw [hm] at hpow
    exact hpow.le.trans (q.val i).2.isLt
  refine ⟨S,Finset.sum_le_sum (fun i _ => ?_),⟨fun i => ((q.val i).1,e i),he,?_⟩,?_⟩
  · dsimp;split <;> first | exact hcut i | exact Nat.zero_le _
  · intro d;cases d
    · exact eq.symm
    · rfl
  · intro i;exact ⟨rfl,(hname i) ▸ hm i⟩

private theorem sign_total_lower {r S : ℕ} (hr : 3≤r) (c : BalancedChoice r S) : 2≤S := by
  have hc : r ≤ ∑ i,(c.val i).2 := by
    simpa using Finset.sum_le_sum (s:=univ) (f:=fun _ : Fin r => (1:ℕ)) (g:=fun i=>(c.val i).2)
      (fun i _ => c.property.1 i)
  rw [balanced_total] at hc
  omega

private abbrev Codes (r K : ℕ) := (k : Fin (K+1)) × BalancedChoice r (k.val+2)

private theorem active_encoding {r : ℕ} (hr : 3≤r) {T : ℝ} {b : Fin r→ℝ} {G : Fin r→ℝ→ℂ} {p : ℕ}
    (q : ActivePrimeTuple T b G p) :
    ∃ c : Codes r (maxMode T b), ∀ i,
      (c.2.val i).1=(q.val i).1 ∧ p^(c.2.val i).2=modeInteger (q.val i) := by
  obtain ⟨S,hS,c,hc⟩ := active_prime_data q
  have hl := sign_total_lower hr c
  obtain ⟨k,rfl⟩ : ∃ k,S=k+2 := ⟨S-2,by omega⟩
  exact ⟨⟨⟨k,by omega⟩,c⟩,hc⟩

theorem prime_injective_sum_bound {A B : Type*} [Fintype A] [Fintype B] (f : A→B)
    (hf : Function.Injective f) (w : B→ℝ) (hw : ∀ i,0≤w i) :
    (∑ a,w (f a)) ≤ ∑ b,w b := by
  rw [←Finset.sum_image (f:=w) (g:=f) (s:=univ) (fun a _ b _ h => hf h)]
  apply Finset.sum_le_univ_sum_of_nonneg hw

theorem localPrimeRow_active {r : ℕ} (T : ℝ) (b : Fin r→ℝ) (G : Fin r→ℝ→ℂ) (p : ℕ) :
    localPrimeRow T b G p = ∑ q : ActivePrimeTuple T b G p,actualPrimeTerm T b G q.val := by
  rw [←Finset.sum_subtype (s:=univ.filter fun q : ActualPrimeModes T b => localValid T b p q ∧ actualPrimeTerm T b G q≠0)
    (by simp) (actualPrimeTerm T b G),sum_filter]
  apply sum_congr rfl;intro q _
  change (if localValid T b p q then actualPrimeTerm T b G q else 0)=_
  by_cases h : localValid T b p q
  · by_cases hz : actualPrimeTerm T b G q=0 <;> simp [h,hz]
  · simp [h]

theorem actual_large_prime_row {r : ℕ} (hr : 3≤r) {T : ℝ} (hT : 1<T)
    (b : Fin r→ℝ) (G : Fin r→ℝ→ℂ) (C : Fin r→ℝ) (hG : ∀ i x, ‖G i x‖≤C i)
    {p : ℕ} (hp : 2≤p) :
    ‖localPrimeRow T b G p‖ ≤ ((∏ i,C i)/(Real.log T)^r)*
      ∑ k ∈ range (maxMode T b+1), (Fintype.card (BalancedChoice r (k+2)):ℝ)*(Real.log p)^r/(p:ℝ)^(k+2) := by
  choose code hc using active_encoding (T:=T) (b:=b) (G:=G) (p:=p) hr
  have hinj : Function.Injective code := by
    intro q u h
    apply Subtype.ext
    funext i
    apply Prod.ext
    · exact (hc q i).1.symm.trans (h ▸ (hc u i).1)
    · apply Fin.ext
      have H : modeInteger (q.val i)=modeInteger (u.val i) := (hc q i).2.symm.trans (h ▸ (hc u i).2)
      exact Nat.add_right_cancel H
  let A := (∏ i,C i)/(Real.log T)^r
  let w (z : Codes r (maxMode T b)) := A*((Real.log p)^r/(p:ℝ)^(z.1.val+2))
  have hA : 0≤A := div_nonneg (prod_nonneg (fun i _ => (norm_nonneg _).trans (hG i 0))) (pow_nonneg (Real.log_pos hT).le r)
  have hw (z) : 0≤w z := by dsimp [w];apply mul_nonneg hA;positivity
  rw [localPrimeRow_active]
  refine (norm_sum_le ..).trans ((sum_le_sum (s:=univ) (g:=fun q => w (code q)) (fun q _ => ?_)).trans ?_)
  · have h := balanced_product_bound hT hp G C hG (code q).2
    simpa only [actualPrimeTerm,modeCoefficient_eq_modeValue,hc] using h
  · refine (prime_injective_sum_bound code hinj w hw).trans_eq ?_
    rw [Fintype.sum_sigma,←Fin.sum_univ_eq_sum_range]
    simp only [w,sum_const,card_univ,nsmul_eq_mul,mul_sum]
    apply sum_congr rfl;intro i _;ring

theorem actual_large_prime_mass {r : ℕ} (hr : 3≤r) {T : ℝ} (hT : 1<T)
    (b : Fin r→ℝ) (G : Fin r→ℝ→ℂ) (C : Fin r→ℝ) (hG : ∀ i x, ‖G i x‖≤C i) (N : ℕ) :
    (∑ k ∈ range N,‖localPrimeRow T b G (k+2)‖) ≤
      ((∏ i,C i)/(Real.log T)^r)*(primeGroupConstant r*(2*(2*(r:ℝ))^r)) := by
  let A := (∏ i,C i)/(Real.log T)^r
  have hA : 0≤A := div_nonneg (prod_nonneg (fun i _ => (norm_nonneg _).trans (hG i 0))) (pow_nonneg (Real.log_pos hT).le r)
  have H := sum_le_sum (s:=range N) (fun k _ => actual_large_prime_row hr hT b G C hG (p:=k+2) (by omega))
  rw [←mul_sum] at H
  exact H.trans (mul_le_mul_of_nonneg_left (all_group_weights r N _ (by omega)) hA)

#print axioms actual_large_prime_row
#print axioms actual_large_prime_mass
end Work2.Arithmetic
