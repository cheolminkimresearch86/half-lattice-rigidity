module

public import Work2.W8ExplicitCutoff
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! Executable integer bounds for every derivative of the manuscript bump.
A term (c,p,q) represents c*x^p*z^q*exp(-z), where z=(1-4*x^2)⁻¹.
On the support interior, z' = 8*x*z^2. The rational recurrence and
factorial estimate require no numerical integration or oracle. -/
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Work2.Cutoffs

structure JetTerm where
  coeff : ℤ
  xdeg : ℕ
  zdeg : ℕ

def next (t : JetTerm) : List JetTerm :=
  [⟨t.coeff*t.xdeg, t.xdeg-1,t.zdeg⟩,
   ⟨8*t.coeff*t.zdeg,t.xdeg+1,t.zdeg+1⟩,
   ⟨-8*t.coeff,t.xdeg+1,t.zdeg+2⟩]

def jetTerms : ℕ → List JetTerm
  | 0 => [⟨1,0,0⟩]
  | n+1 => (jetTerms n).flatMap next

def termBound (t : JetTerm) := t.coeff.natAbs * t.zdeg.factorial

/-- Explicit natural-number majorant, computable solely by integer arithmetic. -/
def bumpDerivativeBound (n : ℕ) : ℕ := ((jetTerms n).map termBound).sum

private noncomputable def z (x : ℝ) := (1-4*x^2)⁻¹
private noncomputable def eval (t : JetTerm) (x : ℝ) := (t.coeff:ℝ)*x^t.xdeg*(z x)^t.zdeg*Real.exp (-(z x))
private noncomputable def evalList (ts : List JetTerm) (x : ℝ) := (ts.map (fun t => eval t x)).sum

private theorem pos_denom {x : ℝ} (hx : x∈Ioo (-(1/2):ℝ) (1/2)) : 0<1-4*x^2 := by
  nlinarith [mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)]

private theorem deriv_z {x : ℝ} (hx : x∈Ioo (-(1/2):ℝ) (1/2)) : HasDerivAt z (8*x*(z x)^2) x := by
  have h := ((hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_id x).pow 2).const_mul 4)).inv (pos_denom hx).ne'
  convert! h using 1
  unfold z
  norm_num
  field_simp <;> ring

private theorem deriv_term (t : JetTerm) {x : ℝ} (hx : x∈Ioo (-(1/2):ℝ) (1/2)) :
    HasDerivAt (eval t) (evalList (next t) x) x := by
  have hz := deriv_z hx
  have h := (((((hasDerivAt_id x).pow t.xdeg).const_mul (t.coeff:ℝ)).mul (hz.pow t.zdeg)).mul hz.neg.exp)
  convert! h using 1
  simp only [evalList,next,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,eval,
    Int.cast_mul,Int.cast_natCast,Int.cast_neg,Int.cast_ofNat,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply,id_eq,mul_one]
  cases t.zdeg with
  | zero => simp;ring
  | succ q =>
    simp only [Nat.cast_succ,Nat.succ_sub_one,pow_succ,Nat.add_eq, Nat.succ_eq_add_one]
    ring

private theorem deriv_list (ts : List JetTerm) {x : ℝ} (hx : x∈Ioo (-(1/2):ℝ) (1/2)) :
    HasDerivAt (evalList ts) (evalList (ts.flatMap next) x) x := by
  induction ts with
  | nil => simpa [evalList] using! hasDerivAt_const x (0:ℝ)
  | cons t ts ih =>
    simpa only [evalList,List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
      using! (deriv_term t hx).add ih

private theorem jet_formula (n : ℕ) {x : ℝ} (hx : x∈Ioo (-(1/2):ℝ) (1/2)) :
    iteratedDeriv n explicitBump x = evalList (jetTerms n) x := by
  induction n generalizing x with
  | zero =>
    simp [jetTerms,evalList,eval,explicitBump,expNegInvGlue,not_le.mpr (pos_denom hx),z]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have h : iteratedDeriv n explicitBump =ᶠ[𝓝 x] evalList (jetTerms n) :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) (fun _ hy => ih hy)
    rw [h.deriv_eq]
    exact (deriv_list _ hx).deriv

private theorem abs_eval_le (t : JetTerm) {x : ℝ} (hx : x∈Ioo (-(1/2):ℝ) (1/2)) :
    |eval t x| ≤ termBound t := by
  have hz : 0<z x := inv_pos.mpr (pos_denom hx)
  have hq := Real.pow_div_factorial_le_exp (z x) hz.le t.zdeg
  have hfac : (0:ℝ)<t.zdeg.factorial := by exact_mod_cast Nat.factorial_pos _
  have hzq : z x^t.zdeg*Real.exp (-z x) ≤ t.zdeg.factorial := by
    rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    rw [div_le_iff₀ hfac] at hq
    linarith
  have hxp := pow_le_one₀ (abs_nonneg x) (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩ : |x|≤1) (n:=t.xdeg)
  simp only [eval,abs_mul,abs_pow,abs_of_pos hz,abs_of_pos (Real.exp_pos _),termBound,Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs]
  calc
    _ = (|(t.coeff:ℝ)| * |x|^t.xdeg)*(z x^t.zdeg*Real.exp (-z x)) := by ring
    _ ≤ _ := mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) hxp) hzq (by positivity) (abs_nonneg _)

private theorem evalList_bound (ts : List JetTerm) {x : ℝ} (hx : x∈Ioo (-(1/2):ℝ) (1/2)) :
    |evalList ts x| ≤ (ts.map termBound).sum := by
  induction ts with
  | nil => simp [evalList]
  | cons t ts ih =>
    simp only [evalList,List.map_cons,List.sum_cons,Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (abs_eval_le t hx) ih)

private theorem jet_outside (n : ℕ) {x : ℝ} (hx : x ∉ Icc (-(1/2):ℝ) (1/2)) :
    iteratedDeriv n explicitBump x=0 := by
  induction n generalizing x with
  | zero => simpa using! (not_ne_iff.1 (fun h => hx (explicitBump_support h)) : explicitBump x=0)
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have h : iteratedDeriv n explicitBump =ᶠ[𝓝 x] (fun _ => 0) :=
      Filter.mem_of_superset (isClosed_Icc.isOpen_compl.mem_nhds hx) (fun _ hy => ih hy)
    simp [h.deriv_eq]

theorem explicitBump_derivative_bound (n : ℕ) (x : ℝ) :
    |iteratedDeriv n explicitBump x| ≤ (bumpDerivativeBound n:ℝ) := by
  by_cases hx : x∈Icc (-(1/2):ℝ) (1/2)
  · have hc := (explicitBump_smooth.continuous_iteratedDeriv n (by exact_mod_cast (le_top : (n:ℕ∞)≤⊤))).abs
    have hin : Ioo (-(1/2):ℝ) (1/2) ⊆ {u | |iteratedDeriv n explicitBump u|≤(bumpDerivativeBound n:ℝ)} := by
      intro u hu
      change |iteratedDeriv n explicitBump u| ≤ _
      rw [jet_formula n hu]
      exact evalList_bound _ hu
    have HH := closure_minimal hin (isClosed_le hc continuous_const)
    rw [closure_Ioo (by norm_num)] at HH
    exact HH hx
  · rw [jet_outside n hx,abs_zero];positivity

theorem normalization_inverse_le : (∫ x, explicitBump x)⁻¹ ≤ 18 := by
  have h1 : Real.exp (4/3:ℝ) ≤ 9 := by
    have h := Real.exp_le_exp.mpr (by norm_num : (4/3:ℝ)≤1+1)
    rw [Real.exp_add] at h
    nlinarith [mul_nonneg (sub_nonneg.mpr (by linarith [Real.exp_one_lt_d9] : Real.exp 1≤3)) (show 0≤3+Real.exp 1 by positivity)]
  have hl := explicitBump_mass_lower
  rw [Real.exp_neg] at hl
  rw [←one_div,div_le_iff₀ explicitBump_mass_pos]
  have h2 : (1/9:ℝ) ≤ (Real.exp (4/3:ℝ))⁻¹ := by
    rw [←one_div];exact one_div_le_one_div_of_le (Real.exp_pos _) h1
  linarith

theorem baseKernel_derivative_bound (n : ℕ) (x : ℝ) :
    |iteratedDeriv n baseKernel.density x| ≤ (18*bumpDerivativeBound n:ℕ) := by
  have he : baseKernel.density = fun u => (∫ y, explicitBump y)⁻¹*explicitBump u := by
    funext u; simp only [baseKernel,div_eq_inv_mul]
  rw [he,iteratedDeriv_const_mul_field,abs_mul,abs_of_pos (inv_pos.mpr explicitBump_mass_pos),Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul normalization_inverse_le (explicitBump_derivative_bound n x) (abs_nonneg _) (by norm_num)

#print axioms explicitBump_derivative_bound
#print axioms baseKernel_derivative_bound
end Work2.Cutoffs
