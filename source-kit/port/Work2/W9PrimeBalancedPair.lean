module

public import Work2.W9PrimeOffDiagonal
public import Work2.PrimePairCoefficient

@[expose] public section

/-! The equal-product sum for two labels is the full signed Mangoldt
covariance, including all positive prime powers. -/
noncomputable section
open Set ArithmeticFunction
open scoped BigOperators
namespace Work2.Arithmetic

def primeModeValue (T : ℝ) (G : ℝ→ℂ) (e : Bool) (m : ℕ) : ℂ :=
  -((vonMangoldt m / Real.sqrt m / Real.log T : ℝ):ℂ) *
    G (if e then logFrequency (Real.log T) m else -logFrequency (Real.log T) m)

theorem modeCoefficient_eq_modeValue (T b : ℝ) (G : ℝ→ℂ) (q : PrimeMode T b) :
    modeCoefficient T b G q = primeModeValue T G q.1 (modeInteger q) := rfl

private theorem outside_mode {T b : ℝ} (hT : 1<T) (G : ℝ→ℂ) (hs : Function.support G ⊆ Icc (-b) b)
    {m : ℕ} (hm : ⌊T^b⌋₊<m) (e : Bool) : primeModeValue T G e m=0 := by
  have hp : 0<T := by linarith
  have hr := (Nat.floor_lt (by positivity : 0≤T^b)).mp hm
  have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hp _) hr
  rw [Real.log_rpow hp] at hlog
  have hu : b<logFrequency (Real.log T) m := (lt_div_iff₀ (Real.log_pos hT)).mpr hlog
  have hp' : G (logFrequency (Real.log T) m)=0 := by
    by_contra hn;exact (not_lt_of_ge (hs hn).2) hu
  have hn' : G (-logFrequency (Real.log T) m)=0 := by
    by_contra hn;linarith [(hs hn).1]
  cases e <;> simp [primeModeValue,hp',hn']

/-- The two sign choices at one fixed positive integer, before summing prime powers. -/
theorem balanced_pair_atom (T : ℝ) (G H : ℝ→ℂ) (m : ℕ) :
    (∑ e : Bool, primeModeValue T G e m * primeModeValue T H (!e) m) =
      (diagonalWeight (Real.log T) m:ℂ)*
       (G (logFrequency (Real.log T) m)*H (-logFrequency (Real.log T) m)+
        G (-logFrequency (Real.log T) m)*H (logFrequency (Real.log T) m)) := by
  have hscalar : (vonMangoldt m / Real.sqrt m / Real.log T)^2=diagonalWeight (Real.log T) m := by
    simp [diagonalWeight,div_pow,Real.sq_sqrt (Nat.cast_nonneg m)]
  rw [←hscalar]
  simp [Fintype.sum_bool,primeModeValue,Complex.ofReal_pow]
  ring

private def pairEntry {T a b : ℝ} (G H : ℝ→ℂ) (q : PrimeMode T a) (r : PrimeMode T b) : ℂ :=
  if r.1 = !q.1 ∧ modeInteger r=modeInteger q then
    primeModeValue T G q.1 (modeInteger q)*primeModeValue T H r.1 (modeInteger r) else 0

private theorem pair_entry_correct {T : ℝ} {b : Fin 2→ℝ} (G : Fin 2→ℝ→ℂ) (q : ∀ i, PrimeMode T (b i)) :
    (if modeProduct q true=modeProduct q false then ∏ i,modeCoefficient T (b i) (G i) (q i) else 0) =
      pairEntry (G 0) (G 1) (q 0) (q 1) := by
  simp only [modeProduct,Fin.prod_univ_two,pairEntry,modeCoefficient_eq_modeValue]
  have hz : modeInteger (q 0)=1 → primeModeValue T (G 0) (q 0).1 (modeInteger (q 0))=0 := by
    intro he;simp [he,primeModeValue]
  cases h₀ : (q 0).1 <;> cases h₁ : (q 1).1 <;>
    simp [h₀,h₁] at hz ⊢
  · intro he
    have H : modeInteger (q 0)*modeInteger (q 1)=1 := he.symm
    simp at H
    exact Or.inl (hz H.1)
  · by_cases he : modeInteger (q 0)=modeInteger (q 1) <;> simp [he,eq_comm (a:=modeInteger (q 1))]
  · intro h _;exact Or.inl (hz h)

private theorem pair_row {T a b : ℝ} (hT : 1<T) (G H : ℝ→ℂ)
    (hs : Function.support H ⊆ Icc (-b) b) (q : PrimeMode T a) :
    ∑ r : PrimeMode T b, pairEntry G H q r =
      primeModeValue T G q.1 (modeInteger q)*primeModeValue T H (!q.1) (modeInteger q) := by
  by_cases hN : q.2.val < ⌊T^b⌋₊
  · let r : PrimeMode T b := (!q.1, ⟨q.2.val,hN⟩)
    rw [Finset.sum_eq_single r]
    · simp [pairEntry,r,modeInteger]
    · intro x _ hne
      unfold pairEntry
      apply if_neg
      rintro ⟨he,hm⟩
      exact hne (Prod.ext he (Fin.ext (by simpa [modeInteger,r] using hm)))
    · simp
  · have hval : ⌊T^b⌋₊<modeInteger q := by unfold modeInteger;omega
    rw [outside_mode hT H hs hval,mul_zero]
    apply Finset.sum_eq_zero
    intro x _
    apply if_neg
    rintro ⟨_,he⟩
    have hh := x.2.isLt
    unfold modeInteger at he hval
    omega

theorem primeDiagonal_two {T : ℝ} (hT : 1<T) (b : Fin 2→ℝ) (G : Fin 2→ℝ→ℂ)
    (hs : ∀ i, Function.support (G i)⊆Icc (-b i) (b i)) :
    primeDiagonal T b G =
      ∑' m : ℕ, (diagonalWeight (Real.log T) m:ℂ)*
        ((G 0 (logFrequency (Real.log T) m))*(G 1 (-logFrequency (Real.log T) m))+
         (G 0 (-logFrequency (Real.log T) m))*(G 1 (logFrequency (Real.log T) m))) := by
  let N := ⌊T^(b 0)⌋₊
  let c (m : ℕ) (e : Bool) := primeModeValue T (G 0) e m*primeModeValue T (G 1) (!e) m
  simp_rw [←balanced_pair_atom]
  change _ = ∑' m : ℕ, ∑ e : Bool, c m e
  have hc0 : (∑ e : Bool, c 0 e)=0 := by simp [c,primeModeValue]
  rw [tsum_eq_sum (s:=Finset.range (N+1))]
  · rw [Finset.sum_range_succ',hc0,add_zero,←Fin.sum_univ_eq_sum_range]
    unfold primeDiagonal
    simp_rw [pair_entry_correct]
    let e := piFinTwoEquiv (fun i => PrimeMode T (b i))
    change (∑ q, (fun v : PrimeMode T (b 0) × PrimeMode T (b 1) => pairEntry (G 0) (G 1) v.1 v.2) (e q))=_
    rw [e.sum_comp (fun v : PrimeMode T (b 0) × PrimeMode T (b 1) => pairEntry (G 0) (G 1) v.1 v.2),Fintype.sum_prod_type]
    simp_rw [pair_row hT _ _ (hs 1)]
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    rfl
  · intro m hm
    have hl : N<m := by have := not_lt.mp (Finset.mem_range.not.mp hm);omega
    simp [c,outside_mode hT (G 0) (hs 0) hl]

/-- Appendix B's two-label covariance, for the same diagonal sum occurring
in the smoothed prime-moment expansion. D is a derivative bound for the actual
Fourier product on its support. -/
theorem primeDiagonal_two_covariance {T : ℝ} (hT : 1<T) (hl : 1≤Real.log T)
    (b : Fin 2→ℝ) (G : Fin 2→ℝ→ℂ) (hs : ∀ i, Function.support (G i)⊆Icc (-b i) (b i))
    {U D : ℝ} (hU : 0≤U) (hb : b 0<U) (hD : 0≤D)
    (H' : ℝ→ℂ) (hd : ∀ x,HasDerivAt (fun u => G 0 u*G 1 (-u)) (H' x) x)
    (hc : Continuous H') (hbound : ∀ x∈Icc (-U) U, ‖H' x‖≤D) :
    ‖primeDiagonal T b G - ∫ x : ℝ, ((|x|:ℝ):ℂ)*(G 0 x*G 1 (-x))‖ ≤
      ((10*U+128)/Real.log T)*(2*D)*U := by
  have hs' (x : ℝ) (hx : U≤|x|) : G 0 x*G 1 (-x)=0 := by
    apply mul_eq_zero_of_left
    by_contra hn
    exact (not_lt_of_ge (abs_le.mpr (hs 0 hn))) (hb.trans_le hx)
  rw [primeDiagonal_two hT b G hs]
  simpa only [neg_neg] using diagonal_signed_pairing hd hc hl hU hs' hD hbound

#print axioms primeDiagonal_two_covariance
#print axioms balanced_pair_atom
#print axioms primeDiagonal_two
end Work2.Arithmetic
