module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Rational data for the strict triple cutoff, from a natural reciprocal tolerance.
The formulas use only integer and rational arithmetic. -/
namespace Work2.W8

noncomputable def tripleApproxError (K : ℕ) (r a : ℝ) :=
  (2*(K:ℝ)+1)^2*(16*((K:ℝ)+1)*(1-r+a)) +
  432*(100*(2+Real.log (4*(K:ℝ)))/(4*(K:ℝ)))



def tripleScale (n : ℕ) : ℕ := 200000000*(n+1)
def tripleCutoffIndex (n : ℕ) : ℕ := (tripleScale n)^2
def tripleDenominator (n : ℕ) : ℕ :=
  100000*(2*tripleCutoffIndex n+1)^2*(tripleCutoffIndex n+1)*(n+1)
def tripleR (n : ℕ) : ℚ := 1-1/(tripleDenominator n : ℚ)
def tripleA (n : ℕ) : ℚ := 1/(8*(tripleDenominator n : ℚ))
def tripleAnchorBand (n : ℕ) : ℚ := tripleA n

/-- A constructive choice when the requested unscaled error is at least 1/(n+1). -/
theorem triple_parameters_at (n : ℕ) :
    let K := tripleCutoffIndex n
    let r := (tripleR n : ℝ)
    let a := (tripleA n : ℝ)
    let b := (tripleAnchorBand n : ℝ)
    3≤K ∧ 1/2≤r ∧ r<1 ∧ 0<a ∧ 0<b ∧ 2*r+(b+4*a)<2 ∧
      501*tripleApproxError K r a ≤ (1/((n:ℝ)+1))/2 := by
  let N : ℝ := n+1
  let M : ℝ := 200000000*N
  let K : ℝ := (tripleCutoffIndex n:ℝ)
  let D : ℝ := (tripleDenominator n:ℝ)
  have hN : 1≤N := by dsimp [N];linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hN' : 0<N := zero_lt_one.trans_le hN
  have hM : 1≤M := by dsimp [M];linarith
  have hM' : 0<M := zero_lt_one.trans_le hM
  have hK : K=M^2 := by dsimp [K,M,N,tripleCutoffIndex,tripleScale];push_cast;ring
  have hK1 : 1≤K := by rw [hK];exact one_le_pow₀ hM
  have hK' : 0<K := zero_lt_one.trans_le hK1
  have hD : D=100000*(2*K+1)^2*(K+1)*N := by dsimp [D,K,N,tripleDenominator];push_cast;ring
  have hD1 : 2≤D := by
    rw [hD]
    have H : (2*K+1)^2≥1 := one_le_pow₀ (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H (show 0≤K+1 by positivity))
      hN'.le,mul_le_mul_of_nonneg_right (show (1:ℝ)≤K+1 by linarith) hN'.le,hN]
  have hD' : 0<D := by linarith
  have hK3 : 3≤tripleCutoffIndex n := by
    have hM2 : 2 ≤ (tripleScale n) := by unfold tripleScale;omega
    exact (show 3≤2^2 by decide).trans (Nat.pow_le_pow_left hM2 2)
  have hR : (tripleR n : ℝ) = 1-1/D := by simp [tripleR,D]
  have hA : (tripleA n : ℝ) = 1/(8*D) := by simp [tripleA,D]
  have hB : (tripleAnchorBand n : ℝ) = 1/(8*D) := hA
  dsimp only
  rw [hR,hA,hB]
  have hDI := one_div_pos.mpr hD'
  have hDI8 := one_div_pos.mpr (mul_pos (by norm_num : 0<(8:ℝ)) hD')
  refine ⟨hK3,?_,by linarith only [hDI],hDI8,hDI8,?_,?_⟩
  · have h : (1:ℝ)/D ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hD1
    linarith only [h]
  · have h' : (1/(8*D):ℝ) = 1/D/8 := by ring
    rw [h']
    linarith only [hDI]
  let head := (2*K+1)^2*(16*(K+1)*(1-(1-1/D)+1/(8*D)))
  let tail := 432*(100*(2+Real.log (4*K))/(4*K))
  have hhead : 501*head ≤ (1/N)/4 := by
    have E : 501*head = (501*18/100000)/N := by
      dsimp [head];rw [hD];field_simp [hN'.ne',show K+1≠0 by linarith,show 2*K+1≠0 by linarith] <;> ring
    rw [E,show 1/N/4=(1/4)/N by ring]
    exact div_le_div_of_nonneg_right (by norm_num) hN'.le
  have hlog : Real.log (4*K) ≤ 5*M := by
    rw [hK,Real.log_mul (by norm_num) (pow_ne_zero _ hM'.ne'),Real.log_pow]
    have h₄ := Real.log_le_sub_one_of_pos (by norm_num : 0<(4:ℝ))
    have h₅ := Real.log_le_sub_one_of_pos hM'
    push_cast
    linarith
  have htail : 501*tail ≤ (1/N)/4 := by
    have hsmall : 2+Real.log (4*K) ≤ 7*M := by linarith
    have hfac : 0<4*K := by positivity
    dsimp [tail]
    have H := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall (by norm_num : (0:ℝ)≤100)) hfac.le
    calc
      _ ≤ 501*(432*(100*(7*M)/(4*K))) := by gcongr
      _ ≤ _ := by
        have E : 501*(432*(100*(7*M)/(4*K))) = (501*432*100*7/(4*200000000))/N := by
          rw [hK];dsimp [M];field_simp [hN'.ne'] <;> ring
        rw [E,show 1/N/4=(1/4)/N by ring]
        exact div_le_div_of_nonneg_right (by norm_num) hN'.le
  change 501*(head+tail)≤(1/N)/2
  linarith

theorem exists_triple_parameters {h₀ : ℝ} (hh : 0<h₀) :
    ∃ K : ℕ, 3≤K ∧ ∃ r a B : ℚ,
      (1/2:ℝ)≤r ∧ (r:ℝ)<1 ∧ 0<(a:ℝ) ∧ 0<(B:ℝ) ∧
        2*(r:ℝ)+((B:ℝ)+4*(a:ℝ))<2 ∧ 501*tripleApproxError K r a ≤ h₀/2 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/h₀)
  obtain ⟨hK,hR,hR',hA,hB,hW,hE⟩ := triple_parameters_at n
  have h : 1/((n:ℝ)+1) ≤ h₀ := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [(div_lt_iff₀ hh).mp hn]
  exact ⟨_,hK,_,_,_,hR,hR',hA,hB,hW,hE.trans (by linarith)⟩

#print axioms triple_parameters_at
#print axioms exists_triple_parameters
end Work2.W8
