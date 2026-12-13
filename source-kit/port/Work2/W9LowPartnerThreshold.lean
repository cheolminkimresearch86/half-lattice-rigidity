module

public import Work2.W9FullCorollary
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! Explicit contribution of every possible partner with positive height at
most one, for use in rational threshold budgets. -/
noncomputable section
open Filter Set Finset
namespace Work2.Arithmetic
open W10

theorem small_low_partner_count (hc : PrintedZeroCount) {d V : ℝ} (hd : d≤1) :
    lowPartnerCount (normalizedCounting_of_printed hc) V (Icc (-d) d) ≤ 40000 := by
  let h := normalizedCounting_of_printed hc
  have ht : Real.exp 1≤10 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hl : 1≤Real.log 10 := by simpa using Real.log_le_log (Real.exp_pos _) ht
  have hp : 1≤phi 10 := (le_div_iff₀ (by positivity)).2 (by linarith [Real.pi_lt_four])
  have eqL : lowPrefix 10=Finset.univ := Finset.filter_true_of_mem (fun i _=>i.1.property.2.1.trans (by norm_num))
  have hcount := counted_ten_bound hc
  rw [countedAtHeight,eqL,Finset.card_univ] at hcount
  have hi := Fintype.card_congr (prefixEquiv h (phi 10))
  rw [Fintype.card_coe] at hi
  have hhigh : ((ordinates h).prefixSites d).card ≤ ((ordinates h).prefixSites (phi 10)).card := Finset.card_le_card
    (fun i hi => ((ordinates h).mem_prefix _ _).2 ((((ordinates h).mem_prefix _ _).mp hi).trans (hd.trans hp)))
  have hsum : Fintype.card (BaseLabel (phi 10))+Fintype.card LowLabel ≤ 200 := by exact_mod_cast hcount
  have a : ((ordinates h).prefixSites d).card≤200 := by omega
  have b : Fintype.card LowLabel ≤200 := by omega
  refine (low_partner_bound h V d (Icc (-d) d) (fun _ hu=>abs_le.mpr hu)).trans ?_
  rw [Finset.card_product,Finset.card_univ]
  exact (Nat.mul_le_mul a b).trans (by decide)

/-- Rational-input ceiling, evaluated in the kernel by integer arithmetic. -/
def lowPartnerCutoffQ (ε : ℚ) : ℕ := ⌈max 1 (40000/ε)⌉₊

theorem low_partner_cutoff_spec (hc : PrintedZeroCount) {d V : ℝ} (hd : d≤1) (ε : ℚ) (he : 0<ε)
    (hV : (lowPartnerCutoffQ ε:ℝ)≤V) :
    (lowPartnerCount (normalizedCounting_of_printed hc) V (Icc (-d) d):ℝ)/V≤(ε:ℝ) := by
  have H : (max 1 (40000/ε):ℚ)≤(lowPartnerCutoffQ ε:ℚ) := Nat.le_ceil _
  have H' : (max 1 (40000/(ε:ℝ)))≤V := (by exact_mod_cast H : max 1 (40000/(ε:ℝ))≤(lowPartnerCutoffQ ε:ℝ)) |>.trans hV
  have hε : 0<(ε:ℝ) := by exact_mod_cast he
  apply (div_le_iff₀ (show 0<V by linarith [(le_max_left _ _).trans H'])).2
  exact (by exact_mod_cast small_low_partner_count (V:=V) hc hd : (lowPartnerCount (normalizedCounting_of_printed hc) V (Icc (-d) d):ℝ)≤40000).trans
    (by linarith [(div_le_iff₀ hε).mp ((le_max_right _ _).trans H')])

#eval lowPartnerCutoffQ (1/10)
#print axioms small_low_partner_count
#print axioms low_partner_cutoff_spec
end Work2.Arithmetic
