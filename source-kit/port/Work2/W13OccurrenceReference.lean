module
public import Work2.W13Occurrence
public import Work2.W13SineMomentAssembly
public import Work2.SinePermutationIntegral
public import Work2.W13PhysicalIntegrable
@[expose] public section
/-! The factorial reference is the signed permutation integral. The discrete
partition gives the determinantal sine test, and every coarser partition
is precisely the same expression on the collapsed factors. -/
noncomputable section
open Finset Classical MeasureTheory
namespace Work2.Arithmetic
open Model
local instance instReferencePartition (A : Type*) [Finite A] : Fintype (Setoid A) := Fintype.ofFinite _
local instance instReferenceQuotient {A : Type*} [Finite A] (s : Setoid A) :
    Fintype (Quotient s) := Fintype.ofFinite _
variable {A : Type} [Fintype A] [DecidableEq A]

def sineFactorialValue (g : A → SchwartzMap ℝ ℂ) : ℂ :=
  ∑ σ : Equiv.Perm A, ((σ.sign : ℤ) : ℂ) *
    ∫ y : A → ℝ, (∏ i, g i (y i)) * ∏ c, (sineKernel (y (σ c)-y c) : ℂ)

def sineDiagonalValue (g : A → SchwartzMap ℝ ℂ) (r : Setoid A) : ℂ :=
  ∑ σ : Equiv.Perm (Quotient r), sineDiagramIntegral (fun i => (g i : ℝ → ℂ)) ⟨r,σ⟩

theorem sineDiagonalValue_sum (g : A → SchwartzMap ℝ ℂ) :
    (∑ r : Setoid A, sineDiagonalValue g r) =
      ∑ d : SineDiagram A, sineDiagramIntegral (fun i => (g i : ℝ → ℂ)) d := by
  rw [Fintype.sum_sigma]
  rfl

set_option maxHeartbeats 900000 in
theorem sineDiagonalValue_bot (g : A → SchwartzMap ℝ ℂ) :
    sineDiagonalValue g ⊥ = sineFactorialValue g := by
  let e := occBotEquiv A
  letI : DecidableEq (Quotient (⊥ : Setoid A)) :=
    @Quotient.decidableEq A ⊥ (fun _ _ => Classical.propDecidable _)
  unfold sineDiagonalValue sineFactorialValue
  symm
  refine Finset.sum_bij' (fun σ _ => e.permCongr σ) (fun τ _ => e.permCongr.symm τ)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (fun _ _ => e.permCongr.symm_apply_apply _) (fun _ _ => e.permCongr.apply_symm_apply _) ?_
  intro σ _
  symm
  unfold sineDiagramIntegral
  dsimp only
  rw [Equiv.Perm.sign_permCongr, sine_integral_of_equiv e.symm]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    change g i (y (e.symm (e i))) = g i (y i)
    rw [e.symm_apply_apply]
  · rw [← e.prod_comp]
    apply Finset.prod_congr rfl
    intro i _
    simp [Equiv.permCongr_apply]

theorem sineFactorialValue_eq_sineTest {n : ℕ} (g : Fin n → SchwartzMap ℝ ℂ)
    (F : SchwartzMap (Coordinates n) ℂ) (hF : ∀ x, F x = ∏ i,g i (x i)) :
    sineFactorialValue g = sineTest F := by
  simp only [sineTest,hF,sineFactorialValue]
  rw [sine_factorial_tensor_formula g]
  apply Finset.sum_congr rfl
  intro σ _
  rw [sine_cycle_integral σ g]

theorem physicalFactorial_eq_tuple {n : ℕ} (h : normalizedCounting)
    (g : Fin n → SchwartzMap ℝ ℂ) (F : SchwartzMap (Coordinates n) ℂ)
    (hF : ∀ x, F x = ∏ i,g i (x i)) (T s : ℝ) :
    physicalFactorial h g T s = physicalTuple h F T s := by
  simp only [physicalFactorial,physicalTuple,tupleSum,hF]

theorem physical_sine_collapse (h : normalizedCounting) (g : A → SchwartzMap ℝ ℂ)
    (r : Setoid A) (f : Quotient r → SchwartzMap ℝ ℂ)
    (he : ∀ y : Quotient r → ℝ, (∏ j, f j (y j)) = ∏ i, g i (y (Quotient.mk r i))) :
    physicalDiagonal h g r = physicalFactorial h f ∧
      sineDiagonalValue g r = sineFactorialValue f := by
  constructor
  · funext T s
    apply tsum_congr
    intro q
    exact (he (fun j => linearLocation h T s (q j))).symm
  · unfold sineDiagonalValue sineFactorialValue sineDiagramIntegral
    simp only [he]

#print axioms sineDiagonalValue_sum
#print axioms sineDiagonalValue_bot
#print axioms sineFactorialValue_eq_sineTest
#print axioms physical_sine_collapse
end Work2.Arithmetic
