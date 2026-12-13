module

public import Work2.W9PeriodicCells
public import Work2.W9TupleTail
public import Work2.W9OnePointFull

@[expose] public section

/-! A finite common set of actual occurrence labels for the periodized and full
signed sums, with explicit distances from an interior center to all other labels. -/
noncomputable section
open Finset Set
namespace Work2.Arithmetic
open W10 Model

abbrev PeriodLabel (V : ℝ) := Fin (Fintype.card (BaseLabel V))×ℤ
def periodCore (V : ℝ) : Fin (Fintype.card (BaseLabel V)) ↪ PeriodLabel V :=
  ⟨fun i => (i,0),fun _ _ h => congrArg Prod.fst h⟩
def signedCore (h : normalizedCounting) (V : ℝ) : Fin (Fintype.card (BaseLabel V)) ↪ FullSigned :=
  ⟨fun i => .inr (true,(baseIndex h V i).val),fun _ _ he => (baseIndex h V).injective
    (Subtype.ext (congrArg Prod.snd (Sum.inr.inj he)))⟩
def lowRadius (h : normalizedCounting) := ∑ p : LowSigned,|fullSignedLocation h (.inl p)|
def margin (h : normalizedCounting) (V u : ℝ) := max 0 (min u (V-u)-lowRadius h)

theorem lowRadius_nonneg (h : normalizedCounting) : 0≤lowRadius h :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem outside_period_core (h : normalizedCounting) {V u : ℝ} (hu : 0≤u) (hv : u≤V)
    (p : PeriodLabel V) (hp : p∉Set.range (periodCore V)) :
    margin h V u ≤ |repeatedLocation V p-u| := by
  have h0 : p.2≠0 := fun hz => hp ⟨p.1,Prod.ext rfl hz.symm⟩
  have hy := baseLocation_mem V p.1
  have hV := hu.trans hv
  apply max_le (abs_nonneg _)
  rcases lt_or_gt_of_ne h0 with hn|hn
  · have hk : (p.2:ℝ) ≤ -1 := by exact_mod_cast (show p.2 ≤ -1 by omega)
    unfold repeatedLocation
    linarith [neg_le_abs (baseLocations V p.1+(p.2:ℝ)*V-u),
      mul_le_mul_of_nonneg_right hk hV,min_le_left u (V-u),hy.2,lowRadius_nonneg h]
  · have hk : 1 ≤ (p.2:ℝ) := by exact_mod_cast (show 1≤p.2 by omega)
    unfold repeatedLocation
    linarith [le_abs_self (baseLocations V p.1+(p.2:ℝ)*V-u),
      mul_le_mul_of_nonneg_right hk hV,min_le_right u (V-u),hy.1,lowRadius_nonneg h]

theorem outside_signed_core (h : normalizedCounting) {V u : ℝ}
    (p : FullSigned) (hp : p∉Set.range (signedCore h V)) :
    margin h V u ≤ |fullSignedLocation h p-u| := by
  apply max_le (abs_nonneg _)
  cases p with
  | inl p =>
    have hb : |fullSignedLocation h (.inl p)|≤lowRadius h :=
      Finset.single_le_sum (fun j _ => abs_nonneg (fullSignedLocation h (.inl j))) (Finset.mem_univ p)
    linarith [min_le_left u (V-u),le_abs_self (fullSignedLocation h (.inl p)),neg_le_abs (fullSignedLocation h (.inl p)-u)]
  | inr p =>
    rcases p with ⟨b,i⟩
    cases b with
    | false =>
      change _ ≤ |-(ordinates h).y i-u|
      linarith [min_le_left u (V-u),lowRadius_nonneg h,(ordinates h).positive i,neg_le_abs (-(ordinates h).y i-u)]
    | true =>
      have hi : V<(ordinates h).y i := by
        by_contra! hi
        let j : ((ordinates h).prefixSites V) := ⟨i,((ordinates h).mem_prefix i V).mpr hi⟩
        apply hp
        refine ⟨(baseIndex h V).symm j, ?_⟩
        change (Sum.inr (true, ((baseIndex h V) ((baseIndex h V).symm j)).val) : FullSigned) = _
        rw [Equiv.apply_symm_apply]
      change _ ≤ |(ordinates h).y i-u|
      linarith [min_le_right u (V-u),lowRadius_nonneg h,le_abs_self ((ordinates h).y i-u)]

theorem full_poly_bounds (h : normalizedCounting) {C V u : ℝ} (hC : 0≤C) (hV : 1≤V)
    (hu : |u|≤V) (hg : ∀ x : ℝ, (((ordinates h).signedClosed x (x+1)).card:ℝ)≤C*(1+Real.log (2+|x|))) :
    Summable (fun p => polyWeight (fullSignedLocation h p-u)) ∧
      (∑' p,polyWeight (fullSignedLocation h p-u)) ≤
      ((Fintype.card LowSigned:ℝ)+3*C*(∑' j,tailWeight j))*(1+Real.log (2+V)) := by
  let term := fun p => polyWeight (fullSignedLocation h p-u)
  have hl : Summable (term ∘ Sum.inl) := (hasSum_fintype _).summable
  have hV' : 0≤V := by linarith
  have hlog := Real.log_nonneg (by linarith : 1≤2+V)
  have hT : 0≤∑' j,tailWeight j := tsum_nonneg (fun j => by unfold tailWeight;positivity)
  obtain ⟨hr,hb⟩ := polyWeight_budget _ (by positivity) (signed_cell_budget _ hC hV' hu hg)
  have hr' : Summable (term ∘ Sum.inr) := hr
  refine ⟨(hl.hasSum.sum (f:=term) hr'.hasSum).summable,?_⟩
  change (∑' p,term p)≤_
  rw [Summable.tsum_sum (f:=term) hl hr',tsum_fintype]
  have hlo : (∑ p, (term ∘ Sum.inl) p) ≤ (Fintype.card LowSigned:ℝ) := by
    calc _ ≤ ∑ _p : LowSigned, (1:ℝ) := by
           apply Finset.sum_le_sum
           intro p _
           dsimp [term,polyWeight]
           apply (div_le_one (by positivity)).mpr
           exact one_le_pow₀ (by linarith [abs_nonneg (fullSignedLocation h (.inl p)-u)])
         _ = _ := by simp
  change _ + (∑' p,polyWeight ((ordinates h).signed p-u)) ≤ _
  have hc : 0≤C*(∑' j,tailWeight j)*(1+Real.log (2+V)) := by positivity
  change (∑ b,term (Sum.inl b))≤_ at hlo
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card LowSigned)) hlog]

#print axioms outside_signed_core
#print axioms full_poly_bounds
end Work2.Arithmetic
