module

public import Work2.W9OffDiagonal
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! The finite signed prime-power modes and their absolute coefficient sum.
The zero coefficient at m=1 permits indexing 1,...,floor(T^b) uniformly. -/
noncomputable section
open MeasureTheory Set ArithmeticFunction
open scoped BigOperators ContDiff
namespace Work2.Arithmetic

abbrev PrimeMode (T b : ℝ) := Bool × Fin ⌊T^b⌋₊

def modeInteger {T b : ℝ} (q : PrimeMode T b) := q.2.val+1

def modeCoefficient (T b : ℝ) (G : ℝ→ℂ) (q : PrimeMode T b) : ℂ :=
  let m := modeInteger q
  let u := Real.log m/Real.log T;
  -(vonMangoldt m / Real.sqrt m / Real.log T : ℝ) *
    G (if q.1 then u else -u)

private theorem mode_le {T b : ℝ} (hT : 0<T) (q : PrimeMode T b) : (modeInteger q:ℝ)≤T^b :=
  (Nat.cast_le.mpr (show modeInteger q ≤ ⌊T^b⌋₊ from q.2.isLt)).trans (Nat.floor_le (by positivity))

theorem sum_mode_coefficient {T b C : ℝ} (hT : 1<T) (hb : 0≤b) (hC : 0≤C)
    (G : ℝ→ℂ) (hG : ∀ x, ‖G x‖≤C) :
    ∑ q : PrimeMode T b, ‖modeCoefficient T b G q‖ ≤ 4*b*C*T^(b/2) := by
  let N := ⌊T^b⌋₊
  have hp : 0<T := by linarith
  have hlog := Real.log_pos hT
  have oneBound (q : PrimeMode T b) :
      ‖modeCoefficient T b G q‖ ≤ b*C*(Real.sqrt ((q.2.val:ℝ)+1))⁻¹ := by
    let m := modeInteger q
    have hm : 0<(m:ℝ) := by exact_mod_cast Nat.succ_pos _
    have hLm := (vonMangoldt_le_log (n:=m)).trans (Real.log_le_log hm (mode_le hp q))
    rw [Real.log_rpow hp] at hLm
    have hn : 0≤vonMangoldt m / Real.sqrt m / Real.log T := by
      exact div_nonneg (div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _)) hlog.le
    have hbound : vonMangoldt m / Real.sqrt m / Real.log T ≤ b*(Real.sqrt m)⁻¹ := by
      calc
        _ = (vonMangoldt m / Real.log T) * (Real.sqrt m)⁻¹ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hlog).mpr hLm) (by positivity)
    rw [modeCoefficient,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg hn]
    have H := mul_le_mul hbound (hG (if q.1 then Real.log m/Real.log T else -(Real.log m/Real.log T)))
      (norm_nonneg _) (mul_nonneg hb (by positivity : 0≤(Real.sqrt m)⁻¹))
    simpa [m,modeInteger,mul_comm,mul_left_comm,mul_assoc] using H
  have sumBound := Finset.sum_le_sum (fun (q : PrimeMode T b) (_ : q∈Finset.univ) => oneBound q)
  change _ ≤ 4*b*C*T^(b/2)
  refine sumBound.trans ?_
  rw [Fintype.sum_prod_type]
  simp only [←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
  have hroot : Real.sqrt (N:ℝ) ≤ T^(b/2) := by
    rw [show T^(b/2)=Real.sqrt (T^b) by rw [Real.sqrt_eq_rpow,←Real.rpow_mul hp.le];congr 1;ring]
    exact Real.sqrt_le_sqrt (Nat.floor_le (by positivity))
  nlinarith [mul_le_mul_of_nonneg_left ((sum_inv_sqrt N).trans (mul_le_mul_of_nonneg_left hroot (by norm_num))) (mul_nonneg hb hC)]

def modeProduct {k : ℕ} {T : ℝ} {b : Fin k → ℝ} (q : ∀ i, PrimeMode T (b i)) (sign : Bool) : ℕ :=
  ∏ i, if (q i).1 = sign then modeInteger (q i) else 1

theorem modeProduct_pos {k : ℕ} {T : ℝ} {b : Fin k → ℝ}
    (q : ∀ i, PrimeMode T (b i)) (sign : Bool) : 0<modeProduct q sign :=
  Finset.prod_pos (fun i _ => by split <;> simp [modeInteger])

theorem modeProduct_bound {k : ℕ} {T : ℝ} (hT : 0<T) {b : Fin k → ℝ} (q : ∀ i, PrimeMode T (b i)) :
    (modeProduct q true:ℝ)*modeProduct q false ≤ (T^((∑ i,b i)/2))^2 := by
  have he : modeProduct q true*modeProduct q false=∏ i,modeInteger (q i) := by
    unfold modeProduct
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    cases (q i).1 <;> simp
  rw [←Nat.cast_mul,he,Nat.cast_prod]
  rw [←Real.rpow_natCast,←Real.rpow_mul hT.le,show (∑ i,b i)/2*(2:ℕ) = ∑ i,b i by push_cast;ring,
    Real.rpow_sum_of_pos hT]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => mode_le hT (q i))

#print axioms sum_mode_coefficient
#print axioms modeProduct_bound
end Work2.Arithmetic
