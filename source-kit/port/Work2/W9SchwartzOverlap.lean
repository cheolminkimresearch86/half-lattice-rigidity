module

public import Work2.W9CommonPeriod
public import Work2.W9TupleIntegrable
public import Work2.W9SignedTest

@[expose] public section

/-! Arbitrary-order pointwise error at a moving center in the base window.
Factorial labels that occur in both families agree exactly. -/
noncomputable section
open Finset Set MeasureTheory
namespace Work2.Arithmetic
open Model W10

def weightConstant (C : ℝ) := (Fintype.card LowSigned:ℝ)+3*C*(∑' j,tailWeight j)
def logFactor (V : ℝ) := 1+Real.log (2+V)
theorem weightConstant_nonneg {C : ℝ} (hC : 0≤C) : 0≤weightConstant C := by
  have hT : 0≤∑' j,tailWeight j := tsum_nonneg fun j => by unfold tailWeight;positivity
  unfold weightConstant;positivity
theorem logFactor_one {V : ℝ} (hV : 0≤V) : 1≤logFactor V := by
  dsimp [logFactor]; linarith [Real.log_nonneg (by linarith : 1≤2+V)]

theorem repeat_poly_bounds (h : normalizedCounting) {C V : ℝ} (hC : 0≤C) (hV : 1≤V)
    (hg : ∀ x : ℝ, (((ordinates h).signedClosed x (x+1)).card:ℝ)≤C*(1+Real.log (2+|x|))) (u : ℝ) :
    Summable (fun p => polyWeight (repeatedLocation V p-u)) ∧
    (∑' p,polyWeight (repeatedLocation V p-u)) ≤ weightConstant C*logFactor V := by
  have hL := logFactor_one (show 0≤V by linarith)
  obtain ⟨hs,hb⟩ := polyWeight_budget _ (show 0≤3*C*logFactor V by positivity)
    (periodic_cell_budget h hC hV hg u)
  refine ⟨hs,hb.trans ?_⟩
  change 3*C*logFactor V*(∑' j,tailWeight j) ≤ _
  unfold weightConstant
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card LowSigned)) (show 0≤logFactor V by linarith)]

def repeatTuple {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) (V u : ℝ) :=
  tupleSum (fun p => repeatedLocation V p-u) F
theorem overlap_pointwise {n : ℕ} (h : normalizedCounting) {C K V u : ℝ}
    (F : SchwartzMap (Coordinates n) ℂ) (hK : 0≤K)
    (hF : ∀ z, ‖F z‖ ≤ K*∏ j,(1+‖z j‖)^(-(6:ℝ)))
    (hC : 0≤C) (hV : 1≤V)
    (hg : ∀ x : ℝ, (((ordinates h).signedClosed x (x+1)).card:ℝ)≤C*(1+Real.log (2+|x|)))
    (hu : 0≤u) (hv : u≤V) :
    ‖repeatTuple F V u - signedTuple h F u‖ ≤
      2*K*(weightConstant C*logFactor V)^n/(1+margin h V u)^2 := by
  have hr : 0≤margin h V u := le_max_left _ _
  obtain ⟨hp,hp'⟩ := repeat_poly_bounds h hC hV hg u
  obtain ⟨hs,hs'⟩ := full_poly_bounds h (u:=u) hC hV (by simpa [abs_of_nonneg hu] using hv) hg
  have a := outside_tuple_bound _ (periodCore V) F hr hK hF (outside_period_core h hu hv) hp
  have b := outside_tuple_bound _ (signedCore h V) F hr hK hF (outside_signed_core h) hs
  have p (i) : repeatedLocation V (periodCore V i) = baseLocations V i := by
    change baseLocations V i + ((0:ℤ):ℝ)*V = baseLocations V i
    simp
  have s (i) : fullSignedLocation h (signedCore h V i) = baseLocations V i := baseIndex_location h V i
  simp only [p] at a
  simp only [s] at b
  have A := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tsum_nonneg fun _ => polyWeight_nonneg _) hp' n)
    (show 0 ≤ K/(1+margin h V u)^2 by positivity)
  have B := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tsum_nonneg fun _ => polyWeight_nonneg _) hs' n)
    (show 0 ≤ K/(1+margin h V u)^2 by positivity)
  have e := norm_sub_le_norm_sub_add_norm_sub (repeatTuple F V u) (∑ l : Fin n↪Fin (Fintype.card (BaseLabel V)),F (fun i => baseLocations V (l i)-u)) (signedTuple h F u)
  rw [norm_sub_rev (∑ l : Fin n↪Fin (Fintype.card (BaseLabel V)),F (fun i => baseLocations V (l i)-u)) (signedTuple h F u)] at e
  apply e.trans
  change _≤_
  calc _ ≤ K/(1+margin h V u)^2*(weightConstant C*logFactor V)^n +
           K/(1+margin h V u)^2*(weightConstant C*logFactor V)^n := add_le_add (a.trans A) (b.trans B)
       _ = _ := by ring

theorem integrable_window_tuples {n : ℕ} (h : normalizedCounting) (hg : (ordinates h).SignedCellGrowth)
    (F : SchwartzMap (Coordinates n) ℂ) {V : ℝ} (hV : 1≤V) :
    IntegrableOn (repeatTuple F V) (Ioc 0 V) ∧ IntegrableOn (signedTuple h F) (Ioc 0 V) := by
  obtain ⟨C,hC,hg⟩ := hg
  obtain ⟨K,hK,hF⟩ := schwartz_product_decay F 4
  have hw := weightConstant_nonneg hC
  have hL := logFactor_one (show 0≤V by linarith)
  let B := K*(weightConstant C*logFactor V)^n
  have hs := fun u => repeat_poly_bounds h hC hV hg u
  have ht := fun u => full_poly_bounds h hC (V:=max 1 |u|) (le_max_left _ _) (le_max_right _ _) hg
  have P := measurable_tuple _ F (fun u => (hs u).1)
  have S := measurable_tuple _ F (fun u => (ht u).1)
  haveI : IsFiniteMeasure (volume.restrict (Ioc 0 V)) := isFiniteMeasure_restrict.mpr (by simp)
  constructor
  · apply (integrable_const (μ:=volume.restrict (Ioc 0 V)) B).mono' P.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro u
    exact (all_tuple_bound _ F hK hF (hs u).1).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tsum_nonneg fun _ => polyWeight_nonneg _) (hs u).2 n) hK)
  · apply (integrable_const (μ:=volume.restrict (Ioc 0 V)) B).mono' S.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hb := full_poly_bounds h (u:=u) hC hV (by simpa [abs_of_nonneg hu.1.le] using hu.2) hg
    exact (all_tuple_bound _ F hK hF hb.1).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tsum_nonneg fun _ => polyWeight_nonneg _) hb.2 n) hK)

#print axioms overlap_pointwise
#print axioms integrable_window_tuples
end Work2.Arithmetic
