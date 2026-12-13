module

public import Work2.W13PrimePairs
public import Work2.W13PrimeThird
public import Work2.W13PrimeLocal

@[expose] public section

/-! The independent row of a paired block is the exact two-mode diagonal,
including both signs and all prime powers. Dummy prime names have zero weight. -/
noncomputable section
open Finset Classical
namespace Work2.Arithmetic

private theorem pair_common {T : ℝ} {b : Fin 2→ℝ} {G : Fin 2→ℝ→ℂ}
    (q : ∀ i,PrimeMode T (b i)) (hc : (∏ i,modeCoefficient T (b i) (G i) (q i))≠0)
    (hd : modeProduct q true=modeProduct q false) :
    ∀ i,modePrime (q i)=modePrime (q 0) := by
  obtain ⟨p,e,hp,he,hm,hs⟩ := mode_prime_groups q hc hd
  have hn (i) : modePrime (q i)=p i := by
    rw [modePrime,←hm,Nat.pow_minFac (he i).ne',(hp i).minFac_eq]
  obtain ⟨j,hj,heq⟩ := other_same_prime (fun i => (q i).1) p e he hs 0
  intro i
  fin_cases j <;> fin_cases i <;> simp_all

theorem pair_local_total (T : ℝ) (b : Fin 2→ℝ) (G : Fin 2→ℝ→ℂ) {N : ℕ}
    (hN : ⌊T^(b 0)⌋₊≤N) :
    (∑ p : Fin (N+1),localPrimeRow T b G p.val) = primeDiagonal T b G := by
  unfold primeDiagonal localPrimeRow
  rw [sum_comm]
  apply sum_congr rfl;intro q _
  let P := ∏ i,modeCoefficient T (b i) (G i) (q i)
  change (∑ p : Fin (N+1), if localValid T b p.val q then P else 0) =
      if modeProduct q true=modeProduct q false then P else 0
  by_cases hz : P=0
  · simp [hz]
  by_cases hd : modeProduct q true=modeProduct q false
  · rw [if_pos hd]
    have H := pair_common q hz hd
    let z : Fin (N+1) := ⟨modePrime (q 0),Nat.lt_succ_of_le
      ((Nat.minFac_le (Nat.succ_pos _)).trans ((show modeInteger (q 0)≤⌊T^(b 0)⌋₊ from (q 0).2.isLt).trans hN))⟩
    rw [sum_eq_single z]
    · exact if_pos ⟨H,hd⟩
    · intro p _ hp
      exact if_neg (fun h => hp (Fin.ext (h.1 0).symm))
    · simp
  · rw [if_neg hd]
    exact sum_eq_zero (fun p _ => if_neg (fun h => hd h.2))

theorem actual_singleton_zero (T : ℝ) (b : Fin 1→ℝ) (G : Fin 1→ℝ→ℂ) (p : ℕ) :
    localPrimeRow T b G p = 0 := by
  rw [localPrimeRow_active]
  apply sum_eq_zero;intro q _
  obtain ⟨_,e,hp,he,hm,H⟩ := mode_prime_groups q.val q.property.2 q.property.1.2
  obtain ⟨j,hj,_⟩ := other_same_prime _ _ e he H 0
  exact False.elim (hj (Subsingleton.elim ..))

theorem inactive_small_name {r : ℕ} (hr : 0<r) (T : ℝ) (b : Fin r→ℝ)
    (G : Fin r→ℝ→ℂ) {p : ℕ} (hp : p<2) :
    localPrimeRow T b G p=0 := by
  rw [localPrimeRow_active]
  apply sum_eq_zero;intro q _
  obtain ⟨P,e,hP,he,hm⟩ := mode_prime_power_data q.val q.property.2
  let i : Fin r := ⟨0,hr⟩
  have hn := q.property.1.1 i
  rw [modePrime,←hm,Nat.pow_minFac (he i).ne',(hP i).minFac_eq] at hn
  exact False.elim ((not_lt_of_ge (hn ▸ (hP i).two_le)) hp)

#print axioms pair_local_total
#print axioms actual_singleton_zero
#print axioms inactive_small_name
end Work2.Arithmetic
