module

public import Work2.W10MomentFromTests

@[expose] public section

/-! All integer local moments in equation (moment) of Section 7.  The finite
window contains both signs, all multiplicities and the finite low zeros, as in
the full occurrence family used to define the translated correlations. -/
noncomputable section
open Finset Set MeasureTheory Filter
open scoped Topology
namespace Work2.Arithmetic
open Model

def fullClosed (h : normalizedCounting) (a b : ℝ) : Finset FullSigned :=
  (Finset.univ.filter (fun p : LowSigned => a≤fullSignedLocation h (.inl p) ∧ fullSignedLocation h (.inl p)≤b)).disjSum
    ((ordinates h).signedClosed a b)

@[simp] theorem mem_fullClosed (h : normalizedCounting) (a b : ℝ) (p : FullSigned) :
    p∈fullClosed h a b ↔ a≤fullSignedLocation h p ∧ fullSignedLocation h p≤b := by
  cases p with
  | inl p => simp [fullClosed]
  | inr p => simp [fullClosed,fullSignedLocation]

def fullUnitCount (h : normalizedCounting) (u : ℝ) : ℝ := ((fullClosed h u (u+1)).card:ℝ)

private theorem integrable_full_unit_powers (h : normalizedCounting) (m : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun u => fullUnitCount h u ^m) volume a b := by
  classical
  let S := fullClosed h (min a b) (max a b+1)
  let g (u : ℝ) := ∑ p∈S,(Icc (fullSignedLocation h p-1) (fullSignedLocation h p)).indicator (fun _ => (1:ℝ)) u
  have hm : Measurable g := Finset.measurable_sum _ (fun p _ => measurable_const.indicator measurableSet_Icc)
  have hmem (u : ℝ) (hu : u ∈ uIcc a b) :
      S.filter (fun p => u∈Icc (fullSignedLocation h p-1) (fullSignedLocation h p)) = fullClosed h u (u+1) := by
    ext p
    simp only [Finset.mem_filter,S,mem_fullClosed,Set.mem_Icc]
    constructor
    · rintro ⟨_,hp,hp'⟩;exact ⟨hp',by linarith⟩
    · rintro ⟨hp,hp'⟩;exact ⟨⟨hu.1.trans hp,by linarith [hu.2]⟩,by linarith,hp⟩
  have he (u : ℝ) (hu : u∈uIcc a b) : fullUnitCount h u=g u := by
    rw [fullUnitCount,←hmem u hu,Finset.natCast_card_filter]
    simp [g,Set.indicator]
  have hb (u : ℝ) : 0≤g u ∧ g u≤S.card := by
    constructor
    · apply Finset.sum_nonneg
      intro i hi
      simp only [Set.indicator];split <;> norm_num
    · calc g u ≤ ∑ _p∈S,(1:ℝ) := by
            apply Finset.sum_le_sum;intro p hp;simp only [Set.indicator];split <;> norm_num
           _ = _ := by simp
  rw [intervalIntegrable_iff']
  apply (integrableOn_congr_fun (g:=fun u => (g u)^m) (fun u hu => congrArg (·^m) (he u hu)) measurableSet_uIcc).mpr
  apply Measure.integrableOn_of_bounded (M:=(S.card:ℝ)^m) (isCompact_uIcc.measure_lt_top.ne) (hm.pow_const _).aestronglyMeasurable
  apply ae_of_all
  intro u
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (hb u).1 m)]
  exact pow_le_pow_left₀ (hb u).1 (hb u).2 m

private def reflect : FullSigned → FullSigned
  | .inl (b,j) => .inl (!b,j)
  | .inr (b,j) => .inr (!b,j)

private theorem reflect_involutive : Function.Involutive reflect := by
  rintro (⟨b,j⟩|⟨b,j⟩) <;> cases b <;> rfl

private theorem reflect_location (h : normalizedCounting) (p : FullSigned) :
    fullSignedLocation h (reflect p) = -fullSignedLocation h p := by
  rcases p with ⟨b,j⟩|⟨b,j⟩ <;> cases b <;> simp [fullSignedLocation,reflect,W10.Ordinates.signed]

private theorem power_le_falling (n m : ℕ) : (n:ℝ)^m ≤ (2*(m:ℝ))^m+2^m*(n.descFactorial m:ℝ) := by
  by_cases hn : n≤2*m
  · have hh : (n:ℝ)≤2*(m:ℝ) := by exact_mod_cast hn
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hh m).trans (le_add_of_nonneg_right (by positivity))
  · have hn : n≤2*(n+1-m) := by omega
    have hnat : n^m≤2^m*n.descFactorial m := (Nat.pow_le_pow_left hn m).trans (by
      rw [mul_pow]
      exact Nat.mul_le_mul_left (2^m) (Nat.pow_sub_le_descFactorial n m))
    have h1 : (n:ℝ)^m ≤ 2^m*(n.descFactorial m:ℝ) := by exact_mod_cast hnat
    exact h1.trans (le_add_of_nonneg_left (by positivity))

/-- An explicit strict order-(n+1) test used for all positive moments. -/
def fullMomentTest (n : ℕ) := W8.cellTensor (momentMajorant (n+2) (by omega)) n

theorem strict_fullMomentTest (n : ℕ) : StrictTest (fullMomentTest n) := by
  apply W8.strict_cellTensor _ (momentMajorant_band _ _) n
  have hp : 0<100*((n+2:ℕ):ℝ) := by positivity
  rw [←mul_div_assoc,div_lt_iff₀ hp]
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem full_count_power_pointwise (h : normalizedCounting) (n : ℕ) (u : ℝ) :
    (fullUnitCount h u)^(n+1) ≤ (2*((n+1:ℕ):ℝ))^(n+1) + 2^(n+1)*(signedTuple h (fullMomentTest n) |u|).re := by
  classical
  let S := fullClosed h u (u+1)
  let mirror : FullSigned ↪ FullSigned := if u<0 then ⟨reflect,reflect_involutive.injective⟩ else Function.Embedding.refl _
  let e := (Function.Embedding.subtype (·∈S)).trans mirror
  have hnear (p : S) : |fullSignedLocation h (e p)-(|u|)|≤1 := by
    obtain ⟨hl,hr⟩ := (mem_fullClosed h u (u+1) p.val).mp p.property
    by_cases hu : u<0
    · simp only [e,mirror,if_pos hu,Function.Embedding.trans_apply,Function.Embedding.coe_subtype,
        Function.Embedding.coeFn_mk,reflect_location,abs_of_neg hu]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · simp only [e,mirror,if_neg hu,Function.Embedding.trans_apply,Function.Embedding.coe_subtype,
        Function.Embedding.refl_apply,abs_of_nonneg (le_of_not_gt hu)]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  let E (l : Fin (n+1) ↪ S) := l.trans e
  have hE : Function.Injective E := by intro a b h;apply Function.Embedding.ext;intro i;exact e.injective (DFunLike.congr_fun h i)
  let W (l : Fin (n+1) ↪ FullSigned) := ∏ i,momentWeight (n+2) (fullSignedLocation h (l i)-|u|)
  have hL := (Classical.choose_spec (polynomial_compact_budget h |u| (abs_nonneg u)) |u| (by simp)).1
  obtain ⟨K,hK,hF⟩ := schwartz_product_decay (fullMomentTest n) 4
  have hsum := (all_tuple_bound _ _ hK hF hL).1
  have hW : Summable W := by
    apply Complex.summable_ofReal.mp
    simpa only [W,fullMomentTest,W8.cellTensor_apply,momentMajorant_apply,Complex.ofReal_prod] using hsum
  have hsmall (l : Fin (n+1) ↪ S) : 1≤W (E l) := by
    calc 1 = ∏ _i : Fin (n+1),(1:ℝ) := by simp
         _ ≤ _ := Finset.prod_le_prod₀ (by intros;norm_num) (fun i _ => momentWeight_lower_radius_one (by omega : 2≤n+2) (hnear (l i)))
  have hb := Summable.tsum_le_tsum_of_inj (f := fun _ : Fin (n+1) ↪ S => (1:ℝ)) (g:=W) E hE
    (fun l _ => Finset.prod_nonneg (fun _ _ => momentWeight_nonneg _ _)) hsmall (hasSum_fintype _).summable hW
  have he : (signedTuple h (fullMomentTest n) |u|).re = ∑' l,W l := by
    unfold signedTuple tupleSum
    simp_rw [fullMomentTest,W8.cellTensor_apply,momentMajorant_apply,← Complex.ofReal_prod,← Complex.ofReal_tsum,Complex.ofReal_re]
    rfl
  rw [he]
  have hb' : (S.card.descFactorial (n+1):ℝ) ≤ ∑' l,W l := by simpa [tsum_fintype] using hb
  exact (power_le_falling S.card (n+1)).trans (add_le_add_right (mul_le_mul_of_nonneg_left hb' (by positivity)) _)

/-- The manuscript's two-sided averaged unit-cell estimate for every integer
order m=n+1, from the convergence of just one strict test at that order. -/
theorem full_local_moment_of_signed_test (h : normalizedCounting) (n : ℕ) {a : ℂ}
    (hlim : Tendsto (signedTest h (fullMomentTest n)) atTop (𝓝 a)) :
    ∃ C : ℝ, ∀ Z : ℝ, 1≤Z → (∫u in (-Z)..Z,(fullUnitCount h u)^(n+1))≤C*(Z+1) :=
  symmetric_moment_of_signed_test h _ hlim _ (fun u => by dsimp [fullUnitCount];positivity)
    (integrable_full_unit_powers h (n+1)) (by positivity) (by positivity) (full_count_power_pointwise h n)

#print axioms strict_fullMomentTest
#print axioms full_local_moment_of_signed_test
end Work2.Arithmetic
