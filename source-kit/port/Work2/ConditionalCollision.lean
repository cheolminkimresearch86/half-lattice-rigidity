module

public import Work2.ErgodicConclusion
public import Work2.Averages

@[expose] public section

/-! The last collision-intensity calculation in Section 5. Conditional
stationarity and the mean on the active parity are derived from the original
one-site stationarity and pair kernel. The only fourth-order input here is
the conditional variance value when that event has positive probability. -/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace Work2.Windows

noncomputable def occupationNat (i : ℕ) (N : ℤ → ℕ) : ℝ := N (i:ℤ)

theorem cond_memLp_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Set Ω}
    (hp : μ E ≠ 0) {f : Ω → ℝ} {p : ENNReal} (h : MemLp f p μ) :
    MemLp f p (cond μ E) :=
  (h.restrict E).smul_measure (ENNReal.inv_ne_top.mpr hp)

private theorem vacant_preimage_even (k : ℕ) :
    siteShift ((2*k:ℕ):ℤ) ⁻¹' vacant 1 = vacant 1 := by
  ext N
  change (∀ j : ℤ, j%2=1 → N (((2*k:ℕ):ℤ)+j)=0) ↔ _
  constructor
  · intro h j hj
    have hh := h (j-((2*k:ℕ):ℤ)) (by omega)
    simpa using hh
  · intro h j hj
    exact h _ (by omega)

theorem active_parity_mean (Q : Measure (ℤ → ℕ)) [IsProbabilityMeasure Q] (c : ℝ)
    (hs : ∀ i : ℤ, MeasurePreserving (siteShift i) Q Q)
    (h₂ : ∀ i, MemLp (occupationNat i) 2 Q) (hcov : PairCovarianceFormula Q c)
    (hp : Q (vacant 1) ≠ 0) :
    (∫ N, occupationNat 0 N ∂cond Q (vacant 1)) = 1 := by
  let E := vacant 1
  let ν := cond Q E
  let W := centeredWindow centeredOccupation
  let a := ∫ N, occupationNat 0 N ∂ν
  letI : IsProbabilityMeasure ν := cond_isProbabilityMeasure_of_finite hp (measure_ne_top _ _)
  have h₂ν (i : ℕ) : MemLp (occupationNat i) 2 ν := cond_memLp_of_memLp hp (h₂ i)
  have hc₂ (i : ℕ) : MemLp (centeredOccupation i) 2 Q := (h₂ i).sub (memLp_const _)
  have hprod (i j : ℕ) : Integrable (fun N => centeredOccupation i N * centeredOccupation j N) Q :=
    (hc₂ i).integrable_mul (hc₂ j)
  have hmean (k : ℕ) : (∫ N, occupationNat (2*k) N ∂ν) = a := by
    let T := siteShift ((2*k:ℕ):ℤ)
    have ht : MeasurePreserving T ν ν := conditional_preserving (hs _) (measurableSet_vacant 1)
      (by rw [vacant_preimage_even])
    have hm : Measurable (occupationNat 0) :=
      (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (measurable_pi_apply _)
    have hh := integral_map (μ := ν) ht.measurable.aemeasurable (f := occupationNat 0) hm.aestronglyMeasurable
    rw [ht.map_eq] at hh
    simpa [a,occupationNat,T,siteShift] using hh.symm
  have hWmean (m : ℕ) (hm : m ≠ 0) : (∫ N, W m N ∂ν) = a-1 := by
    have hn : (m:ℝ) ≠ 0 := by exact_mod_cast hm
    have heq : W m =ᵐ[ν] (fun N => (∑ k ∈ Finset.range m, occupationNat (2*k) N)/(m:ℝ)-1) := by
      filter_upwards [ae_cond_mem (μ := Q) (measurableSet_vacant 1)] with N hN
      change centeredWindow centeredOccupation m N = _
      rw [centeredWindow_split]
      have ho (k : ℕ) : centeredOccupation (2*k+1) N = -(1/2) := by
        have hh : N (((2*k+1):ℕ):ℤ) = 0 := hN _ (by omega)
        simp only [centeredOccupation,hh,Nat.cast_zero,zero_sub]
      simp only [parityWindow, Nat.add_zero,ho]
      change ((∑ k ∈ Finset.range m, (occupationNat (2*k) N-1/2))/(m:ℝ)) +
        (∑ _k ∈ Finset.range m, -(1/2))/(m:ℝ) = _
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_range,nsmul_eq_mul]
      field_simp
      ring
    have hI : Integrable (fun N => ∑ k ∈ Finset.range m, occupationNat (2*k) N) ν :=
      integrable_finsetSum _ (fun k _ => (h₂ν _).integrable one_le_two)
    rw [integral_congr_ae heq, integral_sub (hI.div_const _) (integrable_const _), integral_div,
      integral_finsetSum _ (fun k _ => (h₂ν _).integrable one_le_two)]
    simp [hmean, nsmul_eq_mul, hn]
  let C := (Q E)⁻¹.toReal
  have hbound (m : ℕ) (hm : m ≠ 0) : (a-1)^2 ≤ C*(1/(m:ℝ)) := by
    have hlp (i : ℕ) : MemLp (centeredOccupation i) 2 ν := cond_memLp_of_memLp hp (hc₂ i)
    have hW : MemLp (W m) 2 ν := by
      change MemLp (fun N => (∑ i ∈ Finset.range (2*m), centeredOccupation i N)/(m:ℝ)) 2 ν
      simpa [W,centeredWindow,div_eq_mul_inv,mul_comm] using
        (memLp_finsetSum (Finset.range (2*m)) (fun i _ => hlp i)).const_mul (m:ℝ)⁻¹
    have hh := variance_nonneg (W m) ν
    rw [variance_eq_sub hW,hWmean m hm] at hh
    have hi : (∫ N, (W m N)^2 ∂ν) ≤ C * (1/(m:ℝ)) := by
      unfold ν ProbabilityTheory.cond
      rw [integral_smul_measure,smul_eq_mul]
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      apply (integral_mono_measure Measure.restrict_le_self
        (ae_of_all _ (fun _ => sq_nonneg _)) (centeredWindow_sq_integrable _ hprod _)).trans
      exact even_window_second_moment_le centeredOccupation (fun i j : ℕ => halfSine ((j:ℤ)-(i:ℤ)))
        (c/2) hprod hcov m
    change 0 ≤ (∫ N, (W m N)^2 ∂ν) - (a-1)^2 at hh
    linarith
  have hlim := tendsto_one_div_atTop_nhds_zero_nat.const_mul C
  rw [mul_zero] at hlim
  have hle : (a-1)^2 ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact hbound m (by omega)
  change a=1
  nlinarith [sq_nonneg (a-1)]

/-- Confinement, equation (11) and the conditional variance on the nonnull
even-active event imply c=p/4, including the case of zero event probability. -/
theorem collision_quarter_of_conditional_variance (Q : Measure (ℤ → ℕ)) [IsProbabilityMeasure Q]
    (c : ℝ) (hc : c = 2 * ∫ N, (falling2 (N 0) : ℝ) ∂Q)
    (hs : ∀ i : ℤ, MeasurePreserving (siteShift i) Q Q)
    (h₂ : ∀ i, MemLp (occupationNat i) 2 Q) (hcov : PairCovarianceFormula Q c)
    (hconf : ∀ᵐ N ∂Q, ∀ i j : ℤ, 2 ≤ N i → (j-i)%2 = 1 → N j = 0)
    (hvar : Q (vacant 1) ≠ 0 → variance (occupationNat 0) (cond Q (vacant 1)) = 1/4) :
    c = Q.real (vacant 1 ∪ vacant 0)/4 := by
  have hc₂ (i : ℕ) : MemLp (centeredOccupation i) 2 Q := (h₂ i).sub (memLp_const _)
  have hprod (i j : ℕ) : Integrable (fun N => centeredOccupation i N * centeredOccupation j N) Q :=
    (hc₂ i).integrable_mul (hc₂ j)
  have h0 := empty_null_of_pair_kernel Q (fun i j : ℕ => halfSine ((j:ℤ)-(i:ℤ)))
    (c/2) hprod hcov
  have hsplit := (parity_conditioning Q hs h0).1.1
  have hoff : ∀ᵐ N ∂Q, N ∉ vacant 1 → N 0 ≤ 1 := by
    filter_upwards [hconf] with N hN hout
    by_contra! h
    apply hout
    intro j hj
    exact hN 0 j (by omega) (by omega)
  by_cases hp : Q (vacant 1) = 0
  · have hno : ∀ᵐ N ∂Q, N ∉ vacant 1 := by
      simpa only [ae_iff,not_not,Set.setOf_mem_eq] using hp
    have hf : (fun N : ℤ → ℕ => (falling2 (N 0) : ℝ)) =ᵐ[Q] 0 := by
      filter_upwards [hoff,hno] with N hN hn
      have hh := hN hn
      have hcases : N 0=0 ∨ N 0=1 := by omega
      rcases hcases with hh|hh <;> simp [falling2,hh]
    rw [hc,integral_congr_ae hf]
    simp only [Pi.zero_apply,integral_zero,mul_zero]
    have hz : Q.real (vacant 1) = 0 := by simp [measureReal_def,hp]
    linarith
  · have hv := collision_from_conditional_variance (μ := Q) hp (fun N : ℤ → ℕ => N 0) hoff
      (cond_memLp_of_memLp hp (h₂ 0)) (active_parity_mean Q c hs h₂ hcov hp)
    change _ = 2 * Q.real (vacant 1) * variance (occupationNat 0) (cond Q (vacant 1)) at hv
    rw [hvar hp] at hv
    linarith

#print axioms active_parity_mean
#print axioms collision_quarter_of_conditional_variance
end Work2.Windows
