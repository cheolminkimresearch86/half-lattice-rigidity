module

public import Work2.W13PrimeRows

@[expose] public section

/-! For three labels, a balanced prime pattern cannot have two distinct
primes. Thus the entire third-order diagonal is a suppressed large row. -/
noncomputable section
open Finset Classical MeasureTheory
open scoped ContDiff
namespace Work2.Arithmetic

theorem other_same_prime {r : ℕ} (q : Fin r → Bool) (p e : Fin r → ℕ)
    (he : ∀ i,0<e i)
    (h : ∀ z,(∑ i ∈ univ.filter (fun i => q i=true ∧ p i=z),e i)=
      ∑ i ∈ univ.filter (fun i => q i=false ∧ p i=z),e i) (i : Fin r) :
    ∃ j,j≠i ∧ p j=p i := by
  by_contra! hn
  have side (d : Bool) : (∑ j ∈ univ.filter (fun j => q j=d ∧ p j=p i),e j)=
      if q i=d then e i else 0 := by
    rw [sum_filter,sum_eq_single i]
    · simp
    · intro j _ hj;simp [hn j hj]
    · simp
  have H := h (p i)
  rw [side,side] at H
  have hi := he i
  cases hh : q i <;> simp [hh] at H <;> omega

private theorem three_common {T : ℝ} {b : Fin 3→ℝ} {G : Fin 3→ℝ→ℂ}
    (q : ∀ i,PrimeMode T (b i)) (hc : (∏ i,modeCoefficient T (b i) (G i) (q i))≠0)
    (hd : modeProduct q true=modeProduct q false) :
    2 ≤ modePrime (q 0) ∧ ∀ i,modePrime (q i)=modePrime (q 0) := by
  obtain ⟨p,e,hp,he,hm,hs⟩ := mode_prime_groups q hc hd
  have hn (i) : modePrime (q i)=p i := by
    rw [modePrime,←hm,Nat.pow_minFac (he i).ne',(hp i).minFac_eq]
  have h := other_same_prime (fun i => (q i).1) p e he hs
  have same : ∀ i,p i=p 0 := by
    obtain ⟨i,hi,h₀⟩ := h 0
    obtain ⟨j,hj,h₁⟩ := h 1
    obtain ⟨k,hk,h₂⟩ := h 2
    intro a
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases a <;> simp_all
  exact ⟨hn 0 ▸ (hp 0).two_le,fun i => (hn i).trans ((same i).trans (hn 0).symm)⟩

theorem third_diagonal_rows (T : ℝ) (b : Fin 3→ℝ) (G : Fin 3→ℝ→ℂ) :
    primeDiagonal T b G = ∑ k ∈ range (maxMode T b+1),localPrimeRow T b G (k+2) := by
  unfold primeDiagonal localPrimeRow
  rw [Finset.sum_comm]
  apply sum_congr rfl;intro q _
  let P := ∏ i,modeCoefficient T (b i) (G i) (q i)
  change (if modeProduct q true=modeProduct q false then P else 0)=
    ∑ k ∈ range _,if localValid T b (k+2) q then P else 0
  by_cases hz : P=0
  · simp [hz]
  by_cases hd : modeProduct q true=modeProduct q false
  · rw [if_pos hd]
    obtain ⟨hp,he⟩ := three_common q hz hd
    let p := modePrime (q 0)
    have h2 : 2≤p := hp
    have hub : p≤maxMode T b := Nat.le_of_lt_succ (primeName 0 (q 0)).isLt
    rw [sum_eq_single (p-2)]
    · rw [if_pos ⟨fun i => (he i).trans (show p=p-2+2 by omega),hd⟩]
    · intro k _ hk
      apply if_neg;intro hv
      have h0 : p=k+2 := hv.1 0
      omega
    · intro h;exact False.elim (h (mem_range.mpr (by omega)))
  · rw [if_neg hd]
    symm
    apply sum_eq_zero;intro k _
    exact if_neg (fun hv => hd hv.2)

theorem prime_diagonal_three_bound {T : ℝ} (hT : 1<T) (b : Fin 3→ℝ) (G : Fin 3→ℝ→ℂ)
    (C : Fin 3→ℝ) (hG : ∀ i x, ‖G i x‖≤C i) :
    ‖primeDiagonal T b G‖ ≤ ((∏ i,C i)/(Real.log T)^3)*(primeGroupConstant 3*(2*(2*(3:ℝ))^3)) := by
  rw [third_diagonal_rows]
  exact (norm_sum_le ..).trans (actual_large_prime_mass (by decide : 3≤3) hT b G C hG _)

/-- For every admissible triple of compact-frequency tests, the true smoothed
product of the three signed prime series tends to zero with an explicit bound. -/
theorem prime_series_three_bound {T : ℝ} (hT : 1<T) (b C : Fin 3→ℝ)
    (G : Fin 3→ℝ→ℂ) (hb : ∀ i,0≤b i) (hC : ∀ i,0≤C i)
    (hG : ∀ i x, ‖G i x‖≤C i) (hs : ∀ i, Function.support (G i) ⊆ Set.Icc (-b i) (b i))
    {h : ℝ→ℂ} (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) {D : ℚ}
    (hD : D<2) (hband : (∑ i,b i)≤(D:ℝ)) :
    ‖(T:ℂ)⁻¹*(∫ s : ℝ, h (s/T)*∏ i,primeSeries T (G i) s)‖ ≤
      (2^(integrationDepth D)*(∫ x : ℝ, ‖iteratedDeriv (integrationDepth D) h x‖)*(∏ i,4*b i*C i))/T +
      (((∏ i,C i)/(Real.log T)^3)*(primeGroupConstant 3*(2*(2*(3:ℝ))^3)))*‖∫ x : ℝ,h x‖ := by
  let E := (T:ℂ)⁻¹*(∫ s : ℝ, h (s/T)*∏ i,primeSeries T (G i) s)
  let P := primeDiagonal T b G
  let Z := ∫ x : ℝ,h x
  have ho := prime_off_diagonal_rational hT b C hb hC G hG hs hh hc hD hband
  have hd := prime_diagonal_three_bound hT b G C hG
  calc
    ‖E‖ = ‖(E-P*Z)+P*Z‖ := by rw [sub_add_cancel]
    _ ≤ ‖E-P*Z‖+‖P*Z‖ := norm_add_le .. 
    _ ≤ _ := by rw [norm_mul];exact add_le_add ho (mul_le_mul_of_nonneg_right hd (norm_nonneg Z))

#print axioms prime_series_three_bound
#print axioms third_diagonal_rows
#print axioms prime_diagonal_three_bound
end Work2.Arithmetic
