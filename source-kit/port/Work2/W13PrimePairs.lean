module

public import Work2.W13PrimeRows

@[expose] public section

/-! The absolute mass lost when two pair blocks use the same prime is
bounded by a convergent log-power series over the common prime. -/
noncomputable section
open Finset Classical
namespace Work2.Arithmetic

private theorem two_shape {S : ℕ} (c : BalancedChoice 2 S) :
    (c.val 1).1= !(c.val 0).1 ∧ (c.val 0).2=S ∧ (c.val 1).2=S := by
  have h := c.property.2 true
  have H := c.property.2 false
  have h₀ := c.property.1 0
  have h₁ := c.property.1 1
  rw [Fin.sum_univ_two] at h H
  cases h0 : (c.val 0).1 <;> cases h1 : (c.val 1).1 <;> simp_all <;> omega

private theorem pair_encoding {T : ℝ} {b : Fin 2→ℝ} {G : Fin 2→ℝ→ℂ} {p : ℕ}
    (q : ActivePrimeTuple T b G p) :
    ∃ c : Bool × Fin (maxMode T b), (q.val 0).1=c.1 ∧ (q.val 1).1= !c.1 ∧
      modeInteger (q.val 0)=p^(c.2.val+1) ∧ modeInteger (q.val 1)=p^(c.2.val+1) := by
  obtain ⟨S,hS,c,hc⟩ := active_prime_data q
  obtain ⟨hs,h₀,h₁⟩ := two_shape c
  have hpos := (h₀ ▸ c.property.1 0)
  obtain ⟨k,rfl⟩ : ∃ k,S=k+1 := ⟨S-1,by omega⟩
  refine ⟨⟨(c.val 0).1,k,by omega⟩,(hc 0).1.symm,(hc 1).1.symm.trans hs,?_,?_⟩
  · simpa only [←h₀] using (hc 0).2.symm
  · simpa only [←h₁] using (hc 1).2.symm

private theorem mode_ext {T b : ℝ} {q u : PrimeMode T b} (hs : q.1=u.1)
    (hm : modeInteger q=modeInteger u) : q=u := Prod.ext hs (Fin.ext (Nat.add_right_cancel hm))

private theorem pair_exponent_bound {T : ℝ} (hT : 1<T) {p : ℕ} (hp : 2≤p) (e : ℕ) (s : Bool)
    (G : Fin 2→ℝ→ℂ) (C : Fin 2→ℝ) (hG : ∀ i x, ‖G i x‖≤C i) :
    ‖primeModeValue T (G 0) s (p^(e+1))*primeModeValue T (G 1) (!s) (p^(e+1))‖ ≤
    (C 0*C 1/(Real.log T)^2)*(Real.log p)^2/(p:ℝ)^(e+1) := by
  have hc := (norm_nonneg _).trans (hG 0 0)
  have hl : 0≤Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤p by omega))
  have ht := (Real.log_pos hT).le
  rw [norm_mul]
  refine (mul_le_mul (prime_power_mode_bound hT hp (Nat.succ_pos e) _ _ (hG 0) s)
    (prime_power_mode_bound hT hp (Nat.succ_pos e) _ _ (hG 1) (!s)) (norm_nonneg _) (by positivity)).trans_eq ?_
  calc
    _ = (C 0*C 1/(Real.log T)^2)*(Real.log p)^2/(Real.sqrt ((p:ℝ)^(e+1)))^2 := by ring
    _ = _ := by rw [Real.sq_sqrt (by positivity)]

theorem actual_pair_prime_row {T : ℝ} (hT : 1<T) (b : Fin 2→ℝ) (G : Fin 2→ℝ→ℂ)
    (C : Fin 2→ℝ) (hG : ∀ i x, ‖G i x‖≤C i) {p : ℕ} (hp : 2≤p) :
    ‖localPrimeRow T b G p‖ ≤ (4*C 0*C 1/(Real.log T)^2)*(Real.log p)^2/p := by
  choose code hc using pair_encoding (T:=T) (b:=b) (G:=G) (p:=p)
  have hinj : Function.Injective code := by
    intro q u h
    apply Subtype.ext;funext i;fin_cases i
    · exact mode_ext ((hc q).1.trans (h ▸ (hc u).1.symm)) ((hc q).2.2.1.trans (h ▸ (hc u).2.2.1.symm))
    · exact mode_ext ((hc q).2.1.trans (h ▸ (hc u).2.1.symm)) ((hc q).2.2.2.trans (h ▸ (hc u).2.2.2.symm))
  let A := (C 0*C 1/(Real.log T)^2)*(Real.log p)^2
  let w (z : Bool×Fin (maxMode T b)) := A/(p:ℝ)^(z.2.val+1)
  have hp' : (2:ℝ)≤p := by exact_mod_cast hp
  have hA : 0≤A := mul_nonneg (div_nonneg (mul_nonneg ((norm_nonneg _).trans (hG 0 0))
    ((norm_nonneg _).trans (hG 1 0))) (sq_nonneg _)) (sq_nonneg _)
  have hw (z) : 0≤w z := div_nonneg hA (by positivity)
  rw [localPrimeRow_active]
  refine (norm_sum_le ..).trans ((sum_le_sum (s:=univ) (g:=fun q => w (code q)) (fun q _ => ?_)).trans ?_)
  · simp only [actualPrimeTerm,Fin.prod_univ_two,modeCoefficient_eq_modeValue,(hc q).1,(hc q).2.1,(hc q).2.2.1,(hc q).2.2.2]
    exact pair_exponent_bound hT hp _ _ G C hG
  · refine (prime_injective_sum_bound code hinj w hw).trans ?_
    have hgeom (k : ℕ) : A/(p:ℝ)^(k+1) ≤ (A/p)*(1/2:ℝ)^k := by
      have invp : (p:ℝ)⁻¹≤1/2 := by rw [←one_div];exact one_div_le_one_div_of_le (by norm_num) hp'
      have H := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr p.cast_nonneg) invp k) (div_nonneg hA p.cast_nonneg)
      simpa only [pow_succ,div_mul_eq_div_div,inv_pow,div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_comm,mul_left_comm] using H
    have H : (∑ k ∈ range (maxMode T b), A/(p:ℝ)^(k+1)) ≤ A/p*2 := (sum_le_sum (s:=range (maxMode T b)) (fun k _ => hgeom k)).trans
      (by rw [←mul_sum];exact mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (div_nonneg hA p.cast_nonneg))
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    dsimp only [w]
    simp only [Fin.sum_univ_eq_sum_range (fun k : ℕ => A/(p:ℝ)^(k+1))]
    calc
      _ ≤ A/p*2 + A/p*2 := add_le_add H H
      _ = _ := by dsimp [A];ring

theorem actual_pair_collision_mass {T : ℝ} (hT : 1<T) (b d : Fin 2→ℝ) (G H : Fin 2→ℝ→ℂ)
    (C D : Fin 2→ℝ) (hG : ∀ i x, ‖G i x‖≤C i) (hH : ∀ i x, ‖H i x‖≤D i) (N : ℕ) :
    (∑ k ∈ range N,‖localPrimeRow T b G (k+2)‖*‖localPrimeRow T d H (k+2)‖) ≤
      ((4*C 0*C 1/(Real.log T)^2)*(4*D 0*D 1/(Real.log T)^2))*(2*(2*4:ℝ)^4) := by
  let A := (4*C 0*C 1/(Real.log T)^2)*(4*D 0*D 1/(Real.log T)^2)
  have hC (i) := (norm_nonneg _).trans (hG i 0)
  have hD (i) := (norm_nonneg _).trans (hH i 0)
  have hc0 := hC 0
  have hc1 := hC 1
  have hd0 := hD 0
  have hd1 := hD 1
  have hA : 0≤A := by dsimp [A];positivity
  have ht (k : ℕ) : ‖localPrimeRow T b G (k+2)‖*‖localPrimeRow T d H (k+2)‖ ≤
      A*((Real.log (k+2:ℕ))^4/((k:ℝ)+2)^2) := by
    refine (mul_le_mul (actual_pair_prime_row hT b G C hG (p:=k+2) (by omega))
      (actual_pair_prime_row hT d H D hH (p:=k+2) (by omega)) (norm_nonneg _) (by positivity)).trans_eq ?_
    dsimp [A];push_cast; field_simp <;> ring
  refine (sum_le_sum (s:=range N) (fun k _ => ht k)).trans ?_
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ hA
  simpa only [Nat.cast_add,Nat.cast_ofNat] using integer_log_power_bound N 4 (by decide)

private theorem two_active_modes {T : ℝ} {b : Fin 2→ℝ} {G : Fin 2→ℝ→ℂ} {p : ℕ}
    (q : ActivePrimeTuple T b G p) : (q.val 1).1= !(q.val 0).1 ∧
    modeInteger (q.val 1)=modeInteger (q.val 0) := by
  obtain ⟨_,hs,ht,ha,hb⟩ := pair_encoding q
  exact ⟨hs ▸ ht,hb.trans ha.symm⟩

private theorem pair_weight_bound {T : ℝ} (hT : 1<T) (G H : ℝ→ℂ) (C D : ℝ)
    (hG : ∀ x, ‖G x‖≤C) (hH : ∀ x, ‖H x‖≤D) (m : ℕ) (s t : Bool) :
    ‖primeModeValue T G s m * primeModeValue T H t m‖ ≤ C*D*diagonalWeight (Real.log T) m := by
  let a := ArithmeticFunction.vonMangoldt m/Real.sqrt m/Real.log T
  have ha : 0≤a := by dsimp [a]; have hl := Real.log_pos hT;have := ArithmeticFunction.vonMangoldt_nonneg (n:=m);positivity
  have he : a^2 = diagonalWeight (Real.log T) m := by
    simp [a,diagonalWeight,div_pow,Real.sq_sqrt (Nat.cast_nonneg m)]
  let u (d : Bool) := if d then logFrequency (Real.log T) m else -logFrequency (Real.log T) m
  change ‖(-((a:ℂ))*G (u s))*(-((a:ℂ))*H (u t))‖≤_
  simp only [norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg ha]
  rw [←he]
  calc
    _ = a^2*(‖G (u s)‖*‖H (u t)‖) := by ring
    _ ≤ a^2*(C*D) := mul_le_mul_of_nonneg_left (mul_le_mul (hG _) (hH _) (norm_nonneg _) ((norm_nonneg _).trans (hG 0))) (sq_nonneg _)
    _ = _ := mul_comm _ _

private abbrev FullPair {T : ℝ} (b : Fin 2→ℝ) (G : Fin 2→ℝ→ℂ) (N : ℕ) :=
  (i : Fin N) × ActivePrimeTuple T b G (i.val+2)

theorem pair_mass_square_sum {T : ℝ} (hT : 1<T) (b : Fin 2→ℝ) (G : Fin 2→ℝ→ℂ)
    (C : Fin 2→ℝ) (hG : ∀ i x, ‖G i x‖≤C i) (N : ℕ) :
    (∑ k ∈ range N,‖localPrimeRow T b G (k+2)‖) ≤
      2*(C 0*C 1/(Real.log T)^2)*mangoldtSquareSum ⌊T^(b 0)⌋₊ := by
  let f (q : FullPair (T:=T) b G N) := q.2.val 0
  have hi : Function.Injective f := by
    rintro ⟨i,q⟩ ⟨j,u⟩ h
    change q.val 0=u.val 0 at h
    have hp : i=j := Fin.ext (Nat.add_right_cancel ((q.property.1.1 0).symm.trans (h ▸ u.property.1.1 0)))
    subst j
    congr 1
    apply Subtype.ext;funext a;fin_cases a
    · exact h
    · obtain ⟨hs,hm⟩ := two_active_modes q
      obtain ⟨ht,hn⟩ := two_active_modes u
      exact mode_ext (hs.trans (h ▸ ht.symm)) (hm.trans (h ▸ hn.symm))
  let w (q : PrimeMode T (b 0)) := C 0*C 1 * diagonalWeight (Real.log T) (modeInteger q)
  have hw (q) : 0≤w q := mul_nonneg (mul_nonneg ((norm_nonneg _).trans (hG 0 0)) ((norm_nonneg _).trans (hG 1 0)))
    (by dsimp [diagonalWeight];positivity)
  have bound (a : FullPair (T:=T) b G N) : ‖actualPrimeTerm T b G a.2.val‖≤w (f a) := by
    rw [actualPrimeTerm,Fin.prod_univ_two,modeCoefficient_eq_modeValue,modeCoefficient_eq_modeValue,(two_active_modes a.2).2]
    exact pair_weight_bound hT _ _ _ _ (hG 0) (hG 1) _ _ _
  rw [←Fin.sum_univ_eq_sum_range]
  have hb (i : Fin N) : ‖localPrimeRow T b G (i.val+2)‖ ≤
      ∑ q : ActivePrimeTuple T b G (i.val+2),‖actualPrimeTerm T b G q.val‖ := by
    rw [localPrimeRow_active]
    exact norm_sum_le .. 
  refine (sum_le_sum (s:=univ) (fun i _ => hb i)).trans ?_
  refine (show (∑ i : Fin N,∑ q : ActivePrimeTuple T b G (i.val+2),‖actualPrimeTerm T b G q.val‖) ≤ ∑ a : FullPair (T:=T) b G N,w (f a) from ?_).trans ?_
  · rw [Fintype.sum_sigma]
    exact sum_le_sum (fun i _ => sum_le_sum (fun q _ => bound ⟨i,q⟩))
  refine (prime_injective_sum_bound _ hi w hw).trans_eq ?_
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  dsimp [w,modeInteger]
  simp only [Fin.sum_univ_eq_sum_range (fun k : ℕ => C 0*C 1*diagonalWeight (Real.log T) (k+1))]
  have hs (m : ℕ) : C 0*C 1*diagonalWeight (Real.log T) m =
      (C 0*C 1/(Real.log T)^2)*((ArithmeticFunction.vonMangoldt m)^2/m) := by unfold diagonalWeight;ring
  simp_rw [hs]
  rw [←mul_sum]
  have he (n : ℕ) : (∑ k ∈ range n,(ArithmeticFunction.vonMangoldt (k+1))^2/((k+1:ℕ):ℝ))=mangoldtSquareSum n := by
    induction n with
    | zero => simp [mangoldtSquareSum]
    | succ n ih =>
      rw [sum_range_succ,ih,mangoldtSquareSum,mangoldtSquareSum,Finset.sum_Ioc_succ_top (Nat.zero_le n)]
  rw [he];ring

theorem actual_single_pair_mass {T : ℝ} (hT : 1<T) (hl : 1≤Real.log T) (b : Fin 2→ℝ) (hb : 0≤b 0)
    (G : Fin 2→ℝ→ℂ) (C : Fin 2→ℝ) (hG : ∀ i x, ‖G i x‖≤C i) (N : ℕ) :
    (∑ k ∈ range N,‖localPrimeRow T b G (k+2)‖) ≤
      2*(C 0*C 1)*((b 0)^2/2+10*b 0+128) := by
  have hlp := Real.log_pos hT
  have hx := Real.one_le_rpow hT.le hb
  have h := (abs_le.mp (mangoldt_square_real hx)).2
  rw [Real.log_rpow (by linarith : 0<T)] at h
  have hnum : mangoldtSquareSum ⌊T^(b 0)⌋₊ ≤ ((b 0)^2/2+10*b 0+128)*(Real.log T)^2 := by
    have hs : 1≤(Real.log T)^2 := one_le_pow₀ hl
    have he : Real.log T≤(Real.log T)^2 := by nlinarith [mul_nonneg hlp.le (sub_nonneg.mpr hl)]
    nlinarith [mul_nonneg hb (sub_nonneg.mpr he)]
  have hC := mul_nonneg ((norm_nonneg _).trans (hG 0 0)) ((norm_nonneg _).trans (hG 1 0))
  refine (pair_mass_square_sum hT b G C hG N).trans ?_
  calc
    _ ≤ 2*(C 0*C 1/(Real.log T)^2)*(((b 0)^2/2+10*b 0+128)*(Real.log T)^2) :=
      mul_le_mul_of_nonneg_left hnum (by positivity)
    _ = _ := by field_simp <;> ring

#print axioms pair_mass_square_sum
#print axioms actual_single_pair_mass
#print axioms actual_pair_prime_row
#print axioms actual_pair_collision_mass
end Work2.Arithmetic
