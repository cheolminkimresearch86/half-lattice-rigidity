module

public import Work2.W13PrimeRows

@[expose] public section

/-! Reindexing arbitrary blocks of a prime partition. A proof at order r can
be used directly on the quotient fibers that occur in the actual expansion. -/
noncomputable section
open Finset Classical
namespace Work2.Arithmetic

theorem localPrimeRow_reindex {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : A≃B) (T : ℝ) (b : B→ℝ) (G : B→ℝ→ℂ) (p : ℕ) :
    localPrimeRow T (fun i => b (e i)) (fun i => G (e i)) p = localPrimeRow T b G p := by
  let π := Equiv.piCongrLeft (fun i => PrimeMode T (b i)) e
  unfold localPrimeRow
  rw [←π.symm.sum_comp]
  apply sum_congr rfl;intro q _
  have hv :
      localValid T (fun i => b (e i)) p (π.symm q) ↔ localValid T b p q := by
    have hprod (d : Bool) : blockProduct (T:=T) (b:=fun i => b (e i)) (π.symm q) d =
      blockProduct q d := e.prod_comp (fun i => if (q i).1=d then modeInteger (q i) else 1)
    simp only [localValid,hprod]
    exact and_congr_left' (e.forall_congr_right (q:=fun i => modePrime (q i)=p))
  have hor : (∏ i, modeCoefficient T (b (e i)) (G (e i)) (π.symm q i)) =
      ∏ i,modeCoefficient T (b i) (G i) (q i) :=
    e.prod_comp (fun i => modeCoefficient T (b i) (G i) (q i))
  simp only [hv,hor]

theorem localPrimeRow_mass_of_card {A : Type*} [Fintype A] [DecidableEq A]
    (hr : 3≤Fintype.card A) {T : ℝ} (hT : 1<T) (b : A→ℝ) (G : A→ℝ→ℂ)
    (C : A→ℝ) (hG : ∀ i x, ‖G i x‖≤C i) (N : ℕ) :
    (∑ k ∈ range N,‖localPrimeRow T b G (k+2)‖) ≤
      ((∏ i,C i)/(Real.log T)^(Fintype.card A))*
        (primeGroupConstant (Fintype.card A)*(2*(2*(Fintype.card A:ℝ))^(Fintype.card A))) := by
  let e := (Fintype.equivFin A).symm
  have H := actual_large_prime_mass hr hT (fun i => b (e i)) (fun i => G (e i)) (fun i => C (e i))
    (fun i => hG (e i)) N
  simpa only [localPrimeRow_reindex,e.prod_comp C] using H

#print axioms localPrimeRow_reindex
#print axioms localPrimeRow_mass_of_card
end Work2.Arithmetic
