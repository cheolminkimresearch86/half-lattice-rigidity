module

public import Work2.W8TaperRates
public import Work2.W8SpecifiedBump

@[expose] public section

/-! A closed integer majorant for the derivative recurrence. The bound
avoids executing its list of 3^n terms when producing a rational certificate.
Both the normalized anchor and the taper have explicit decay constants. -/
open MeasureTheory Set
namespace Work2.Cutoffs

def jetCoeffQ (n : ℕ) := 16^n * n.factorial
def jetSumQ (n : ℕ) := 3^n * (jetCoeffQ n * (2*n).factorial)

private theorem jetCoeffQ_succ (n : ℕ) : jetCoeffQ (n+1) = jetCoeffQ n * (16*(n+1)) := by
  rw [jetCoeffQ,jetCoeffQ,pow_succ,Nat.factorial_succ]
  ring

private theorem jet_term_bounds (n : ℕ) (t : JetTerm) (ht : t ∈ jetTerms n) :
    t.xdeg ≤ n ∧ t.zdeg ≤ 2*n ∧ t.coeff.natAbs ≤ jetCoeffQ n := by
  induction n generalizing t with
  | zero =>
    simp only [jetTerms,List.mem_singleton] at ht
    subst t
    decide
  | succ n ih =>
    rw [jetTerms,List.mem_flatMap] at ht
    obtain ⟨u,hu,ht⟩ := ht
    obtain ⟨hx,hz,hc⟩ := ih u hu
    rw [jetCoeffQ_succ]
    simp only [Work2.Cutoffs.next,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · refine ⟨by dsimp;omega,by dsimp;omega,?_⟩
      simp only [Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.mul_le_mul hc (by omega)
    · refine ⟨by dsimp;omega,by dsimp;omega,?_⟩
      simp only [Int.natAbs_mul,Int.natAbs_natCast,show (8:ℤ).natAbs = 8 by rfl]
      rw [mul_comm 8,mul_assoc]
      exact Nat.mul_le_mul hc (by omega)
    · refine ⟨by dsimp;omega,by dsimp;omega,?_⟩
      simp only [Int.natAbs_mul,show (-8:ℤ).natAbs = 8 by rfl]
      rw [mul_comm 8]
      exact Nat.mul_le_mul hc (by omega)

private theorem jet_length (n : ℕ) : (jetTerms n).length = 3^n := by
  have hh (l : List JetTerm) : (l.flatMap Work2.Cutoffs.next).length = l.length*3 := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,ih]
      change 3 + _ = _
      omega
  induction n with
  | zero => rfl
  | succ n ih => rw [jetTerms,hh,ih,pow_succ]

theorem bumpDerivativeBound_le_jetSumQ (n : ℕ) : bumpDerivativeBound n ≤ jetSumQ n := by
  have h (l : List JetTerm) (hl : ∀ t ∈ l, t ∈ jetTerms n) :
      (l.map termBound).sum ≤ l.length*(jetCoeffQ n*(2*n).factorial) := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨_,hz,hc⟩ := jet_term_bounds n x (hl x (by simp))
      rw [List.map_cons,List.sum_cons,List.length_cons,add_mul,one_mul,add_comm (termBound x)]
      exact Nat.add_le_add (ih (fun t ht => hl t (List.mem_cons_of_mem x ht)))
        (Nat.mul_le_mul hc (Nat.factorial_le hz))
  rw [bumpDerivativeBound,jetSumQ,←jet_length]
  exact h _ (fun _ h => h)

def decayBudgetQ (n : ℕ) (a : ℚ) : ℚ :=
  (2:ℚ)^n*(1+18*jetSumQ n)*(max 1 a⁻¹)^n

def inverseBudgetQ (n : ℕ) (a : ℚ) : ℚ := 1+decayBudgetQ (2*n) a

def anchorBudgetQ (n : ℕ) (d : ℚ) : ℚ := 2*d*inverseBudgetQ n (2*d)

theorem decayBudgetQ_nonneg (n : ℕ) (a : ℚ) : 0 ≤ decayBudgetQ n a := by
  have h : 0 ≤ max 1 a⁻¹ := zero_le_one.trans (le_max_left _ _)
  unfold decayBudgetQ
  positivity

theorem inverseBudgetQ_nonneg (n : ℕ) (a : ℚ) : 0 ≤ inverseBudgetQ n a :=
  add_nonneg zero_le_one (decayBudgetQ_nonneg _ _)

theorem anchorBudgetQ_nonneg (n : ℕ) {d : ℚ} (hd : 0 < d) : 0 ≤ anchorBudgetQ n d :=
  mul_nonneg (by positivity) (inverseBudgetQ_nonneg _ _)

noncomputable section

theorem chi_budget (n : ℕ) {a : ℚ} (ha : 0 < a) (x : ℝ) :
    chi ((a:ℝ)*x) ≤ (decayBudgetQ n a:ℝ) / (1+|x|)^n := by
  have h : 0 < (a:ℝ) := by exact_mod_cast ha
  have h' : (bumpDerivativeBound n:ℝ) ≤ (jetSumQ n:ℝ) := by exact_mod_cast bumpDerivativeBound_le_jetSumQ n
  refine (chi_scaled_decay n h x).trans ?_
  unfold chiDecayBound decayBudgetQ
  push_cast
  gcongr

theorem base_inverse_budget (n : ℕ) {a : ℚ} (ha : 0 < a) (x : ℝ) :
    ‖inverse baseKernel.density ((a:ℝ)*x)‖ ≤ (inverseBudgetQ n a:ℝ) / (1+|x|)^n := by
  have hk : 0 ≤ (decayBudgetQ (2*n) a:ℝ) := by exact_mod_cast decayBudgetQ_nonneg (2*n) a
  have he := chi_budget (2*n) ha x
  unfold chi at he
  unfold inverseBudgetQ
  push_cast
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,←pow_mul,mul_comm n 2]
  exact he.trans (div_le_div_of_nonneg_right (by nlinarith) (by positivity))

theorem paperAnchor_normalization {d : ℝ} (hd : 0 < d) :
    ((paperKernel d hd).density 0)⁻¹ ≤ 2*d := by
  have hmax (x : ℝ) : explicitBump x ≤ explicitBump 0 :=
    expNegInvGlue.monotone (by nlinarith [sq_nonneg x])
  have hm : (∫ x,explicitBump x) ≤ explicitBump 0 := by
    let J := Icc (-(1/2):ℝ) (1/2)
    rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=J)
      (fun x hx => not_ne_iff.mp (fun h => hx (explicitBump_support h)))]
    have hJ : volume.real J = 1 := by norm_num [J,measureReal_def,Real.volume_Icc]
    have hh := setIntegral_mono_on (s:=J) (μ:=volume) (g:=fun _ => explicitBump 0)
      explicitBump_integrable.integrableOn (integrableOn_const measure_Icc_lt_top.ne)
      measurableSet_Icc (fun x _ => hmax x)
    simpa only [setIntegral_const,hJ,one_smul] using hh
  rw [inv_le_iff_one_le_mul₀ (paperKernel_zero_pos hd),paperKernel_density hd,zero_div,
    ←mul_assoc,mul_inv_cancel₀ (by positivity : (2:ℝ)*d ≠ 0),one_mul]
  exact (one_le_div explicitBump_mass_pos).mpr hm

theorem paperAnchor_budget (n : ℕ) {d : ℚ} (hd : 0 < d) (x : ℝ) :
    ‖paperAnchor d (by exact_mod_cast hd) x‖ ≤ (anchorBudgetQ n d:ℝ) / (1+|x|)^n := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have he := base_inverse_budget n (show (0:ℚ)<2*d by positivity) x
  push_cast at he
  have hz := paperKernel_zero_pos hd'
  rw [paperAnchor,smul_apply,smul_eq_mul,norm_mul,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hz,kernelTest_apply]
  have hh : inverse (paperKernel d hd').density x = inverse baseKernel.density (2*d*x) :=
    inverse_scaleKernel baseKernel (2*d) (by positivity) x
  rw [hh]
  apply (mul_le_mul (paperAnchor_normalization hd') he (norm_nonneg _) (by positivity)).trans_eq
  rw [anchorBudgetQ,Rat.cast_mul,Rat.cast_mul,Rat.cast_ofNat,mul_div_assoc]

#print axioms bumpDerivativeBound_le_jetSumQ
#print axioms paperAnchor_budget
end
end Work2.Cutoffs
