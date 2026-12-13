module

public import Work2.W9SchwartzUnfold
public import Work2.ArithmeticPrefixBound

@[expose] public section

/-! Absolute summability and compact-center bounds for the genuine physical
zero family at each fixed positive scale. Global counting suffices. -/
noncomputable section
open Set Finset MeasureTheory
namespace Work2.Arithmetic
open W10 Model

def linearLocation (h : normalizedCounting) (T s : ℝ) (p : FullSigned) :=
  physical T (fullSignedHeight h p) s

theorem physical_compact_budget (h : normalizedCounting) {T : ℝ} (hT : 0<Real.log T)
    (R : ℝ) (hR : 0≤R) : ∃ B : ℝ,∀ s : ℝ,|s|≤R →
    Summable (fun p => polyWeight (linearLocation h T s p)) ∧
    (∑' p,polyWeight (linearLocation h T s p))≤B := by
  let a := Real.log T/(2*Real.pi)
  have ha : 0<a := div_pos hT (by positivity)
  obtain ⟨D,hD,hg⟩ := prefix_linear h
  let C := 1+R+a⁻¹
  have hC : 0≤C := by dsimp [C];positivity
  let K := D^2*C^4
  have hK : 0≤K := by dsimp [K];positivity
  let major := fun p : Bool×ℕ => K*(1/(1+(p.2:ℝ))^2)
  have hnat : Summable (fun i : ℕ => 1/(1+(i:ℝ))^2) := by
    have hh := ((Real.summable_one_div_nat_pow (p:=2)).mpr (by decide)).comp_injective Nat.succ_injective
    simpa [Function.comp_def,add_comm] using hh
  have hboth := (hasSum_fintype (fun _ : Bool => K)).summable.mul_of_nonneg hnat
    (fun _ => hK) (fun _ => by positivity)
  let low := (Fintype.card LowSigned:ℝ)
  refine ⟨low+∑' p,major p,?_⟩
  intro s hs
  let w := fun p => polyWeight (linearLocation h T s p)
  have hlow : Summable (w ∘ Sum.inl) := (hasSum_fintype _).summable
  have hh (p : Bool×ℕ) : w (.inr p) ≤ major p := by
    let i := p.2
    let t := (occurrenceOrder h i).height
    let v := fullSignedHeight h (.inr p)
    let x := linearLocation h T s (.inr p)
    have ht : 1<t := (occurrenceOrder h i).property.1
    have hvt : |v|=t := by
      rcases p with ⟨b,j⟩
      dsimp [v,fullSignedHeight,i,t] at *
      cases b <;> simp [abs_of_pos (show 0<(occurrenceOrder h j).height by linarith)]
    have hx : x=(v-s)*a := by dsimp [x,v,linearLocation,physical,a];ring
    have htbound : 1+t≤C*(1+|x|) := by
      have h1 : |v-s|=|x| * a⁻¹ := by rw [hx,abs_mul,abs_of_pos ha];field_simp
      have hsum := abs_add_le (v-s) s
      rw [sub_add_cancel,hvt,h1] at hsum
      dsimp [C]; nlinarith [mul_nonneg hR (abs_nonneg x),abs_nonneg x,inv_nonneg.mpr ha.le]
    have hcard : i+1≤((ordinates h).prefixSites ((ordinates h).y i)).card := by
      rw [← Finset.card_range (i+1)]
      apply Finset.card_le_card
      intro j hj
      exact ((ordinates h).mem_prefix _ _).mpr ((ordinates h).sorted (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    have hn := (Nat.cast_le (α:=ℝ)).mpr hcard
    push_cast at hn
    have hcount := hg _ ((ordinates h).positive i).le
    have hy : (ordinates h).y i ≤ t^2 := by
      rw [ordinate_eq_phi,phi]
      change t*Real.log t/(2*Real.pi)≤_
      apply (div_le_iff₀ (by positivity : 0<2*Real.pi)).mpr
      have hl := Real.log_le_sub_one_of_pos (show 0<t by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hl (show 0≤t by linarith),
        mul_nonneg (sq_nonneg t) (show 0≤2*Real.pi-1 by linarith [Real.pi_gt_three])]
    have h1 : 1+(i:ℝ)≤D*(1+t)^2 := by
      have hp := mul_le_mul_of_nonneg_left hy (show 0≤D by linarith)
      nlinarith [mul_nonneg (show 0≤D by linarith) (show 0≤t by linarith)]
    have h2 := pow_le_pow_left₀ (show 0≤1+(i:ℝ) by positivity) h1 2
    have h4 := pow_le_pow_left₀ (show 0≤1+t by linarith) htbound 4
    change 1/(1+|x|)^4 ≤ K*(1/(1+(i:ℝ))^2)
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have hD2 := mul_le_mul_of_nonneg_left h4 (sq_nonneg D)
    dsimp [K]
    nlinarith only [hD2,h2]
  have hs' : Summable (w ∘ Sum.inr) :=
    Summable.of_nonneg_of_le (fun _ => polyWeight_nonneg _) hh hboth
  refine ⟨(hlow.hasSum.sum (f:=w) hs'.hasSum).summable,?_⟩
  change (∑' p,w p)≤_
  rw [Summable.tsum_sum (f:=w) hlow hs',tsum_fintype]
  apply add_le_add _ (hs'.tsum_le_tsum hh hboth)
  calc _ ≤ ∑ _p : LowSigned,(1:ℝ) := by
         apply Finset.sum_le_sum;intro p _
         change 1/(1+|linearLocation h T s (.inl p)|)^4≤1
         apply (div_le_one (by positivity)).mpr
         exact one_le_pow₀ (by linarith [abs_nonneg (linearLocation h T s (.inl p))])
       _ = _ := by simp [low]

#print axioms physical_compact_budget
end Work2.Arithmetic
