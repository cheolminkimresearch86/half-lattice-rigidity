module

public import Work2.TensorCellApproximation
public import Work2.W8TaperRates
public import Work2.W9TupleTail
public import Mathlib.NumberTheory.ZetaValues

@[expose] public section

/-! Integer-controlled constants for the weighted cell norm in Appendix B.1.
The only test-specific inputs are bounds on the explicit test's coordinatewise
fourth-order decay and on the L1 norm of its Fourier transform. -/
noncomputable section
open Set Finset MeasureTheory Filter
namespace Work2.Arithmetic
open Model

theorem tailWeight_mass : (∑' j : ℤ,tailWeight j)≤96 := by
  let f (n : ℕ) := 1/((n:ℝ)+1)^2
  have hS : Summable f := by
    simpa only [f,Nat.cast_add_one] using
      ((summable_nat_add_iff 1).mpr hasSum_zeta_two.summable)
  have he : (∑' n,f n)=Real.pi^2/6 := by
    have hh := hasSum_zeta_two.summable.tsum_eq_zero_add
    rw [hasSum_zeta_two.tsum_eq] at hh
    simpa [f] using hh.symm
  have hn (n : ℕ) : tailWeight (n:ℤ)+tailWeight (-(n+1):ℤ) ≤ 32*f n := by
    have hi : 16/((n:ℝ)+2)^2 ≤ 16/((n:ℝ)+1)^2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    simp only [tailWeight,Int.cast_natCast,Int.cast_neg,Int.cast_add,Int.cast_one,abs_neg,
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),abs_of_nonneg (show 0≤(n:ℝ)+1 by positivity),f]
    convert add_le_add_right hi (16/((n:ℝ)+1)^2) using 1 <;> ring
  rw [←tsum_nat_add_neg_add_one tailWeight_summable]
  apply (tailWeight_summable.nat_add_neg_add_one.tsum_le_tsum hn (hS.mul_left 32)).trans
  rw [tsum_mul_left,he]
  nlinarith [Real.pi_lt_four,Real.pi_pos,mul_nonneg (sub_nonneg.mpr Real.pi_lt_four.le) (show 0≤4+Real.pi by positivity)]

theorem weighted_product_mass (n : ℕ) :
    (∑' j : Fin n→ℤ,∏ i,tailWeight (j i))≤96^n := by
  have hs := tuple_product_sum tailWeight tailWeight_summable (fun j => by unfold tailWeight;positivity) n
  rw [hs.tsum_eq]
  exact pow_le_pow_left₀ (tsum_nonneg (fun j => by unfold tailWeight;positivity)) tailWeight_mass n

theorem explicit_taper_decay {n : ℕ} {a : ℝ} (ha : 0<a) (x : Coordinates n) :
    ‖(taper a x:ℂ)‖ ≤ ((Cutoffs.chiDecayBound 4:ℝ)*(max 1 a⁻¹)^4)^n *
      ∏ i,(1/(1+|x i|)^4) := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (taper_range a x).1]
  let A := (Cutoffs.chiDecayBound 4:ℝ)*(max 1 a⁻¹)^4
  calc taper a x ≤ ∏ i,A*(1/(1+|x i|)^4) := prod_le_prod₀ (fun i _ => Cutoffs.chi_nonneg _) (fun i _ => by
         simpa only [mul_one_div,A] using Cutoffs.chi_scaled_decay 4 ha (x i))
       _ = _ := by rw [prod_mul_distrib];simp [A]

theorem cutoff_rate {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) {H : ℝ} (hH : 0≤H)
    (hF : ∀ x,‖F x‖≤H*∏ i,(1+‖x i‖)^(-(4:ℝ))) (a : ℝ) :
    weightedNorm (fun x => F x-(taper a x:ℂ)*F x) ≤ (8*H*n*96^n)*|a| := by
  have hZ : 0≤∑' j : Fin n→ℤ,∏ i,tailWeight (j i) := tsum_nonneg (fun _ => prod_nonneg (fun i _ => by unfold tailWeight;positivity))
  apply (cutoff_error_bound_of_decay F hH hF a).trans
  gcongr
  · linarith [Real.pi_lt_four]
  · exact weighted_product_mass n

theorem mesh_rate {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) {B σ a : ℝ}
    (hσ : 0≤σ) (ha : 0<a) (hF : ∀ ξ∈Function.support (fourier F), bandwidth ξ≤2-σ)
    (hB : (∫u,‖fourier F u‖)≤B) (K : ℕ) (hK : 0<K) :
    weightedNorm (fun x => (taper a x:ℂ)*(quadrature K σ F x-F x)) ≤
      ((((Cutoffs.chiDecayBound 4:ℝ)*(max 1 a⁻¹)^4)^n)*8*B*n*96^n)*(n/(2*(K:ℝ))) := by
  let A := ((Cutoffs.chiDecayBound 4:ℝ)*(max 1 a⁻¹)^4)^n
  have hA : 0≤A := by dsimp [A];positivity
  have hpi : A*2*Real.pi≤A*8 := by nlinarith [mul_le_mul_of_nonneg_left Real.pi_lt_four.le hA]
  have h0 : (0:ℝ)≤∫u,‖fourier F u‖ := integral_nonneg (fun u => norm_nonneg (fourier F u))
  have hZ : 0≤∑' j : Fin n→ℤ,∏ i,tailWeight (j i) := tsum_nonneg (fun _ => prod_nonneg (fun i _ => by unfold tailWeight;positivity))
  apply (tapered_quadrature_bound_of_decay F hσ hA (explicit_taper_decay ha) hF K hK).trans
  change (A*2*Real.pi*_*_*_)*_ ≤ (A*8*_*_*_)*_
  have hB0 := h0.trans hB
  gcongr <;> first | exact hpi | exact weighted_product_mass n | assumption | positivity

/-- Denominators for the cutoff and mesh are computed by natural arithmetic. -/
def taperDenominator (n H S E : ℕ) := 1+2*n*S+2*(8*H*n*96^n)*E
def meshCoefficient (n D B : ℕ) := (Cutoffs.chiDecayBound 4*D^4)^n*8*B*n*96^n
def meshDenominator (n H B S E : ℕ) :=
  1+n*S+meshCoefficient n (taperDenominator n H S E) B*n*E

/-- Given integer majorants H,B, inverse support margin S and inverse error E,
the computed denominators construct a strict finite tensor sum with actual
weighted cell error below 1/E. The test coefficients are its mesh-box integrals. -/
theorem explicit_tensor_approximation {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ)
    (H B S E : ℕ) (hS : 0<S) (hE : 0<E)
    (hF : ∀ x,‖F x‖≤(H:ℝ)*∏ i,(1+‖x i‖)^(-(4:ℝ)))
    (hB : (∫u,‖fourier F u‖)≤(B:ℝ))
    (hmargin : ∀ ξ∈Function.support (fourier F), bandwidth ξ≤2-1/(S:ℝ)) :
    let a := 1/(taperDenominator n H S E:ℝ)
    let K := meshDenominator n H B S E
    (∀ j : ↥(retained (n:=n) K (1/S)), ∃ G : SchwartzMap (Coordinates n) ℂ,
      StrictTest G ∧ ∀ x, G x=∏ i,(modulation (center K j.val i) (x i)*(Cutoffs.chi (a*x i):ℂ))) ∧
      weightedNorm (fun x => F x-(taper a x:ℂ)*quadrature K (1/S) F x) < 1/(E:ℝ) := by
  let D := taperDenominator n H S E
  let K := meshDenominator n H B S E
  let A := 8*H*n*96^n
  let C := meshCoefficient n D B
  have hD' : 0<D ∧ 2*n*S<D ∧ 2*A*E<D := by dsimp [D,taperDenominator,A];omega
  have hK' : 0<K ∧ n*S<K ∧ C*n*E<K := by dsimp [K,D,C,meshDenominator];omega
  have hD : 0<(D:ℝ) := by exact_mod_cast hD'.1
  have hK : 0<(K:ℝ) := by exact_mod_cast hK'.1
  have hS' : 0<(S:ℝ) := by exact_mod_cast hS
  have hE' : 0<(E:ℝ) := by exact_mod_cast hE
  let a := 1/(D:ℝ)
  have ha : 0<a := by dsimp [a];positivity
  have ha' : max 1 a⁻¹=(D:ℝ) := by
    rw [show a⁻¹=(D:ℝ) by simp [a],max_eq_right (by exact_mod_cast hD'.1)]
  have hm : n/(2*(K:ℝ))+n*a<1/(S:ℝ) := by
    have h₁ : (n:ℝ)/(2*K)<1/(2*S) := (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by
      have hh : (n:ℝ)*S<K := by exact_mod_cast hK'.2.1
      linarith)
    have h₂ : (n:ℝ)*a<1/(2*S) := by
      rw [show (n:ℝ)*a=n/D by dsimp [a];ring,div_lt_div_iff₀ hD (by positivity)]
      have hh : 2*(n:ℝ)*S<D := by exact_mod_cast hD'.2.1
      linarith
    have hz := add_lt_add h₁ h₂
    convert hz using 1 <;> ring
  have hc : weightedNorm (fun x => F x-(taper a x:ℂ)*F x)<1/(2*(E:ℝ)) := by
    apply (cutoff_rate F (Nat.cast_nonneg H) hF a).trans_lt
    rw [abs_of_pos ha,show a=1/(D:ℝ) from rfl,mul_one_div,div_lt_div_iff₀ hD (by positivity)]
    have hh : 2*(8*(H:ℝ)*n*96^n)*E<D := by exact_mod_cast hD'.2.2
    linarith
  have hq : weightedNorm (fun x => (taper a x:ℂ)*(quadrature K (1/S) F x-F x))<1/(2*(E:ℝ)) := by
    apply (mesh_rate F (by positivity) ha hmargin hB K hK'.1).trans_lt
    rw [ha',←mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity)]
    have hh : ((((Cutoffs.chiDecayBound 4:ℝ)*D^4)^n)*8*B*n*96^n)*n*E<K := by exact_mod_cast hK'.2.2
    linarith
  exact ⟨retained_strict_tensor ha hm,(tensor_error_split F ha hm).trans_lt (by linarith [add_lt_add hc hq,show 1/(2*(E:ℝ))+1/(2*E)=1/E by ring])⟩

#print axioms explicit_tensor_approximation
#print axioms cutoff_rate
#print axioms mesh_rate
end Work2.Arithmetic
