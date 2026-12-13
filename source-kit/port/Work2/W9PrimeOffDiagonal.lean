module

public import Work2.W9PrimeModes

@[expose] public section

/-! The diagonal approximation to the smoothed product of the actual finite
prime sums, with the explicit derivative norm and bandwidth loss. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ContDiff
namespace Work2.Arithmetic

def primeModeSignedLog {T b : ℝ} (q : PrimeMode T b) :=
  if q.1 then Real.log (modeInteger q) else -Real.log (modeInteger q)

def primeHeightPhase (s l : ℝ) : ℂ := Complex.exp (((-(s*l) : ℝ):ℂ)*Complex.I)

def primePolynomial (T b : ℝ) (G : ℝ→ℂ) (s : ℝ) : ℂ :=
  ∑ q : PrimeMode T b, modeCoefficient T b G q * primeHeightPhase s (primeModeSignedLog q)

private theorem signed_log_product {k : ℕ} {T : ℝ} {b : Fin k → ℝ} (q : ∀ i, PrimeMode T (b i)) :
    (∑ i, primeModeSignedLog (q i)) = Real.log ((modeProduct q true:ℝ)/modeProduct q false) := by
  have pf (a : Bool) : Real.log (modeProduct q a) =
      ∑ i, Real.log ((if (q i).1=a then modeInteger (q i) else 1:ℕ):ℝ) := by
    unfold modeProduct
    rw [Nat.cast_prod, Real.log_prod]
    intro i _
    exact_mod_cast (show (if (q i).1=a then modeInteger (q i) else 1:ℕ) ≠ 0 by split <;> simp [modeInteger])
  rw [Real.log_div (by exact_mod_cast (modeProduct_pos q true).ne') (by exact_mod_cast (modeProduct_pos q false).ne'),
    pf,pf,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : (q i).1 <;> simp [primeModeSignedLog,h]

private theorem phase_sum {k : ℕ} (s : ℝ) (l : Fin k → ℝ) :
    ∏ i, primeHeightPhase s (l i) = primeHeightPhase s (∑ i,l i) := by
  unfold primeHeightPhase
  rw [←Complex.exp_sum]
  congr 1
  push_cast
  simp only [←Finset.sum_mul,←Finset.mul_sum,Finset.sum_neg_distrib,Complex.ofReal_sum]

private theorem smoothed_product_expansion {k : ℕ} {T : ℝ} (hT : 0<T) (b : Fin k→ℝ)
    (G : Fin k→ℝ→ℂ) {h : ℝ→ℂ} (hh : Continuous h) (hc : HasCompactSupport h) :
    (T:ℂ)⁻¹*(∫ s : ℝ, h (s/T)*∏ i,primePolynomial T (b i) (G i) s) =
      ∑ q : ∀ i, PrimeMode T (b i), (∏ i,modeCoefficient T (b i) (G i) (q i))*
        heightWave h T (Real.log ((modeProduct q true:ℝ)/modeProduct q false)) := by
  let A (q : ∀ i,PrimeMode T (b i)) := ∏ i,modeCoefficient T (b i) (G i) (q i)
  let l (q : ∀ i,PrimeMode T (b i)) := Real.log ((modeProduct q true:ℝ)/modeProduct q false)
  have ew (s : ℝ) : h (s/T)*∏ i,primePolynomial T (b i) (G i) s =
      ∑ q : ∀ i, PrimeMode T (b i), A q*(primeHeightPhase s (l q)*h (s/T)) := by
    simp only [primePolynomial,Fintype.prod_sum,Finset.mul_sum,Finset.prod_mul_distrib,
      phase_sum,signed_log_product]
    apply Finset.sum_congr rfl;intro q _;dsimp [A,l];ring
  have hi (q : ∀ i,PrimeMode T (b i)) : Integrable (fun s => A q*(primeHeightPhase s (l q)*h (s/T))) := by
    have ih : Integrable (fun s:ℝ => h (s/T)) := (hh.integrable_of_hasCompactSupport hc).comp_div hT.ne'
    apply (ih.norm.const_mul ‖A q‖).mono'
    · exact (show Continuous (fun s:ℝ => A q*(primeHeightPhase s (l q)*h (s/T))) by unfold primeHeightPhase;fun_prop).aestronglyMeasurable
    · exact ae_of_all _ (fun s => by simp [primeHeightPhase,norm_mul,Complex.norm_exp])
  simp_rw [ew,integral_finsetSum _ (fun q _ => hi q),Finset.mul_sum,integral_const_mul]
  apply Finset.sum_congr rfl
  intro q _
  dsimp only [heightWave,primeHeightPhase,A,l]
  ring

def primeDiagonal {k : ℕ} (T : ℝ) (b : Fin k→ℝ) (G : Fin k→ℝ→ℂ) : ℂ :=
  ∑ q : ∀ i,PrimeMode T (b i), if modeProduct q true=modeProduct q false
    then ∏ i,modeCoefficient T (b i) (G i) (q i) else 0

theorem prime_off_diagonal {k : ℕ} {T : ℝ} (hT : 1<T) (b C : Fin k→ℝ) (hb : ∀ i,0≤b i)
    (hC : ∀ i,0≤C i) (G : Fin k→ℝ→ℂ) (hG : ∀ i x,‖G i x‖≤C i)
    {h : ℝ→ℂ} (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) (j : ℕ)
    (hj : 1+(∑ i,b i)/2 ≤ (j:ℝ)*(1-(∑ i,b i)/2)) :
    ‖(T:ℂ)⁻¹*(∫ s : ℝ, h (s/T)*∏ i,primePolynomial T (b i) (G i) s)
        - primeDiagonal T b G * ∫ x : ℝ, h x‖ ≤
      (2^j*(∫ x : ℝ, ‖iteratedDeriv j h x‖)*(∏ i,4*b i*C i))/T := by
  let Δ := ∑ i,b i
  let R := T^(Δ/2)
  let J := ∫ x : ℝ, ‖iteratedDeriv j h x‖
  let A (q : ∀ i,PrimeMode T (b i)) := ∏ i,modeCoefficient T (b i) (G i) (q i)
  have hp : 0<T := by linarith
  have hr : 0<R := Real.rpow_pos_of_pos hp _
  have hJ : 0≤J := integral_nonneg (fun _ => norm_nonneg _)
  have H (q : ∀ i,PrimeMode T (b i)) :
      ‖A q*heightWave h T (Real.log ((modeProduct q true:ℝ)/modeProduct q false)) -
         (if modeProduct q true=modeProduct q false then A q else 0)*(∫ x,h x)‖ ≤
        ‖A q‖*((2*R/T)^j*J) := by
    by_cases hEq : modeProduct q true=modeProduct q false
    · have e : Real.log ((modeProduct q true:ℝ)/modeProduct q false)=0 := by
        simp [hEq,div_self (show (modeProduct q false:ℝ)≠0 by exact_mod_cast (modeProduct_pos q false).ne')]
      simp [hEq,e,heightWave_fourier h hp,Real.fourier_real_eq_integral_exp_smul]
      positivity
    · simpa [hEq,norm_mul] using mul_le_mul_of_nonneg_left
        (heightWave_product_bound hh hc hp hr (modeProduct_pos q true) (modeProduct_pos q false) hEq (modeProduct_bound hp q) j) (norm_nonneg (A q))
  have coeff : ∑ q : ∀ i,PrimeMode T (b i), ‖A q‖ ≤ (∏ i,4*b i*C i)*R := by
    simp only [A,norm_prod]
    rw [←Fintype.prod_sum (fun i q => ‖modeCoefficient T (b i) (G i) q‖)]
    have W := Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
      (fun i _ => sum_mode_coefficient hT (hb i) (hC i) (G i) (hG i))
    rw [Finset.prod_mul_distrib] at W
    convert W using 2
    dsimp [R,Δ]
    rw [←Real.rpow_sum_of_pos hp,Finset.sum_div]
  have rpow : R*(R/T)^j ≤ 1/T := by
    have he : R*(R/T)^j = T^(Δ/2+(Δ/2-1)*(j:ℝ)) := by
      rw [Real.rpow_add hp,Real.rpow_mul hp.le,Real.rpow_natCast,Real.rpow_sub hp,Real.rpow_one]
    rw [he,one_div,←Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le hT.le
    change 1+Δ/2≤(j:ℝ)*(1-Δ/2) at hj
    linarith
  rw [smoothed_product_expansion hp b G hh.continuous hc,primeDiagonal,Finset.sum_mul,←Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun q _ => H q)).trans ?_)
  rw [←Finset.sum_mul]
  have le := mul_le_mul_of_nonneg_right coeff (by positivity : 0≤(2*R/T)^j*J)
  refine le.trans ?_
  have W := mul_le_mul_of_nonneg_left rpow (show 0 ≤ 2^j*J*(∏ i,4*b i*C i) from by
    apply mul_nonneg (by positivity);exact Finset.prod_nonneg (fun i _ => mul_nonneg (mul_nonneg (by norm_num) (hb i)) (hC i)))
  calc
    _ = (2^j*J*(∏ i,4*b i*C i))*(R*(R/T)^j) := by rw [mul_div_assoc,mul_pow];ring
    _ ≤ _ := by convert W using 1;ring

/-- The untruncated prime polynomial in Appendix B. The index n represents
m=n+1. The term m=1 is zero by the definition of von Mangoldt. -/
def primeSeries (T : ℝ) (G : ℝ→ℂ) (s : ℝ) : ℂ :=
  ∑' n : ℕ, ∑ e : Bool,
    let m := n+1
    let l := Real.log m
    let u := l/Real.log T;
    -(ArithmeticFunction.vonMangoldt m / Real.sqrt m / Real.log T : ℝ) *
      G (if e then u else -u) * primeHeightPhase s (if e then l else -l)

theorem primePolynomial_eq_series {T b : ℝ} (hT : 1<T) (G : ℝ→ℂ)
    (hs : Function.support G ⊆ Set.Icc (-b) b) (s : ℝ) : primePolynomial T b G s = primeSeries T G s := by
  have hp : 0<T := by linarith
  unfold primeSeries
  rw [tsum_eq_sum (s:=Finset.range ⌊T^b⌋₊)]
  · unfold primePolynomial
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    rw [←Fin.sum_univ_eq_sum_range]
    rfl
  · intro n hn
    simp only [Finset.mem_range,not_lt] at hn
    have hm : 0<(n+1:ℕ) := Nat.succ_pos _
    have hr : T^b < (n+1:ℕ) := (Nat.floor_lt (by positivity : 0≤T^b)).mp (Nat.lt_succ_of_le hn)
    have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hp _) hr
    rw [Real.log_rpow hp] at hlog
    have hu : b < Real.log (n+1:ℕ)/Real.log T := (lt_div_iff₀ (Real.log_pos hT)).mpr hlog
    have hpos : G (Real.log (n+1:ℕ)/Real.log T)=0 := by
      by_contra h;exact (not_lt_of_ge (hs h).2) hu
    have hneg : G (-(Real.log (n+1:ℕ)/Real.log T))=0 := by
      by_contra h;linarith [(hs h).1]
    apply Finset.sum_eq_zero
    intro e _
    cases e <;> simp only [Bool.false_eq_true,if_false,if_true,hpos,hneg,mul_zero,zero_mul]

/-- A rational upper support margin supplies an executable integration depth.
The physical integrand uses the whole signed prime series. -/
theorem prime_off_diagonal_rational {k : ℕ} {T : ℝ} (hT : 1<T) (b C : Fin k→ℝ) (hb : ∀ i,0≤b i)
    (hC : ∀ i,0≤C i) (G : Fin k→ℝ→ℂ) (hG : ∀ i x,‖G i x‖≤C i)
    (hs : ∀ i, Function.support (G i) ⊆ Set.Icc (-b i) (b i))
    {h : ℝ→ℂ} (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) {D : ℚ}
    (hD : D<2) (hband : (∑ i,b i)≤(D:ℝ)) :
    ‖(T:ℂ)⁻¹*(∫ s : ℝ, h (s/T)*∏ i,primeSeries T (G i) s)
        - primeDiagonal T b G * ∫ x : ℝ, h x‖ ≤
      (2^(integrationDepth D)*(∫ x : ℝ, ‖iteratedDeriv (integrationDepth D) h x‖)*(∏ i,4*b i*C i))/T := by
  simp_rw [←fun i => primePolynomial_eq_series hT (G i) (hs i)]
  apply prime_off_diagonal hT b C hb hC G hG hh hc
  have H : 1+(D:ℝ)/2 < (integrationDepth D:ℝ)*(1-(D:ℝ)/2) := by
    exact_mod_cast integrationDepth_spec hD
  have H' := mul_le_mul_of_nonneg_left (by linarith : 1-(D:ℝ)/2≤1-(∑ i,b i)/2)
    (by positivity : 0≤(integrationDepth D:ℝ))
  linarith

#print axioms primePolynomial_eq_series
#print axioms prime_off_diagonal_rational
#print axioms prime_off_diagonal
end Work2.Arithmetic
