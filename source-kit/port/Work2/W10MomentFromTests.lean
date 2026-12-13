module

public import Work2.ArithmeticPrefixBound
public import Work2.W9SignedTest
public import Work2.W9TupleIntegrable
public import Work2.W9MomentMajorant
public import Mathlib.Data.Fintype.CardEmbedding

@[expose] public section

/-! The averaged local third moment of the two-sided unfolded ordinates follows
from a single strict three-point correlation limit and the global counting
asymptotic.  No uniform bound on short-interval counts is needed. -/
noncomputable section
open Filter Finset Set MeasureTheory
open scoped Topology
namespace Work2.Arithmetic
open Model W10

theorem polynomial_compact_budget (h : normalizedCounting) (R : ℝ) (hR : 0≤R) :
    ∃ B : ℝ, ∀ u : ℝ, |u|≤R →
      Summable (fun p => polyWeight (fullSignedLocation h p-u)) ∧
      (∑' p,polyWeight (fullSignedLocation h p-u)) ≤ B := by
  classical
  let Y := ordinates h
  obtain ⟨D,hD,hprefix⟩ := prefix_linear h
  let C := 2*D*(2+R)
  have hC : 0≤C := by dsimp [C];positivity
  refine ⟨(Fintype.card LowSigned:ℝ)+C*(∑' j,tailWeight j),?_⟩
  intro u hu
  let term := fun p => polyWeight (fullSignedLocation h p-u)
  have hs (j : ℤ) (s : Finset W10.Ordinates.SignedLabel)
      (hs : ∀ i∈s,Y.signed i-u∈Icc (j:ℝ) (j+1)) : (s.card:ℝ)≤C*(1+|(j:ℝ)|) := by
    let t := R+|(j:ℝ)|+1
    have ht : 0≤t := by dsimp [t];positivity
    have hsub : s ⊆ Finset.univ (α:=Bool) ×ˢ Y.prefixSites t := by
      intro p hp
      have hh := hs p hp
      apply Finset.mem_product.mpr ⟨Finset.mem_univ _,(Y.mem_prefix _ _).mpr ?_⟩
      rw [←Y.abs_signed p]
      apply abs_le.mpr
      dsimp [t]
      constructor <;> linarith [hh.1,hh.2,(abs_le.mp hu).1,(abs_le.mp hu).2,neg_le_abs (j:ℝ),le_abs_self (j:ℝ)]
    have hh := Nat.cast_le (α:=ℝ).mpr (Finset.card_le_card hsub)
    simp only [Finset.card_product,Finset.card_univ,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat] at hh
    change (s.card:ℝ)≤2*(Y.prefixSites t).card at hh
    calc (s.card:ℝ) ≤ 2*(Y.prefixSites t).card := hh
         _ ≤ 2*(D*(1+t)) := by linarith [hprefix t ht]
         _ ≤ C*(1+|(j:ℝ)|) := by
           dsimp [t,C];nlinarith [mul_nonneg (show 0≤D*(1+R) by positivity) (abs_nonneg (j:ℝ))]
  obtain ⟨hr,hb⟩ := polyWeight_budget (fun p => Y.signed p-u) hC hs
  have hinl : Summable (term ∘ Sum.inl) := (hasSum_fintype _).summable
  have hinr : Summable (term ∘ Sum.inr) := hr
  refine ⟨(hinl.hasSum.sum (f:=term) hinr.hasSum).summable,?_⟩
  change (∑' p,term p)≤_
  rw [Summable.tsum_sum (f:=term) hinl hinr,tsum_fintype]
  apply add_le_add _ hb
  calc ∑ p, (term ∘ Sum.inl) p ≤ ∑ _p : LowSigned,(1:ℝ) := by
          apply Finset.sum_le_sum;intro p hp
          exact (div_le_one (by positivity : 0<(1+|fullSignedLocation h (.inl p)-u|)^4)).mpr
            (one_le_pow₀ (by linarith [abs_nonneg (fullSignedLocation h (.inl p)-u)]))
       _ = _ := by simp

theorem signed_compact_integrable {n : ℕ} (h : normalizedCounting) (F : SchwartzMap (Coordinates n) ℂ)
    (R : ℝ) (hR : 0≤R) : IntegrableOn (signedTuple h F) (Ioc 0 R) := by
  obtain ⟨K,hK,hF⟩ := schwartz_product_decay F 4
  have hs (u : ℝ) := (Classical.choose_spec (polynomial_compact_budget h |u| (abs_nonneg u)) u le_rfl).1
  have hm := measurable_tuple (fullSignedLocation h) F hs
  obtain ⟨B,hB⟩ := polynomial_compact_budget h R hR
  haveI : IsFiniteMeasure (volume.restrict (Ioc 0 R)) := isFiniteMeasure_restrict.mpr (by simp)
  apply (integrable_const (μ:=volume.restrict (Ioc 0 R)) (K*B^n)).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have h' := hB u (by simpa [abs_of_pos hu.1] using hu.2)
  exact (all_tuple_bound _ _ hK hF h'.1).2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (tsum_nonneg (fun _ => polyWeight_nonneg _)) h'.2 n) hK)

theorem momentWeight_lower_radius_one {m : ℕ} (hm : 2≤m) {x : ℝ} (hx : |x|≤1) : 1≤momentWeight m x := by
  have hM : (2:ℝ)≤m := by exact_mod_cast hm
  have h₂ : |x/(2*m)|≤1/4 := by rw [abs_div,abs_of_pos (by positivity : 0<2*(m:ℝ)),div_le_iff₀ (by positivity)];linarith
  have h₃ : |x/(100*m)|≤1/200 := by rw [abs_div,abs_of_pos (by positivity : 0<100*(m:ℝ)),div_le_iff₀ (by positivity)];linarith
  have hπ : |Real.pi*(x/(2*m))|≤1 := by rw [abs_mul,abs_of_pos Real.pi_pos];nlinarith [mul_le_mul_of_nonneg_left h₂ Real.pi_pos.le, Real.pi_lt_four]
  have hq := pow_le_pow_left₀ (abs_nonneg _) hπ 2
  rw [sq_abs,one_pow] at hq
  have hS : 5/6≤sineKernel (x/(2*m)) := by linarith [Cutoffs.sinc_taylor_lower (x/(2*m))]
  have hχ : 24/25≤Cutoffs.chi (x/(100*m)) := by
    have hh := (abs_le.mp (Cutoffs.chi_error (x/(100*m)))).2
    nlinarith [mul_le_mul_of_nonneg_left h₃ Real.pi_pos.le,Real.pi_lt_four]
  exact (by norm_num : (1:ℝ)≤2*(5/6)^2*(24/25)).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤5/6) hS 2) (by norm_num)) hχ (by norm_num) (by positivity))

private abbrev majorant3 := W8.cellTensor (momentMajorant 3 (by decide)) 2

private theorem cube_factorial (n : ℕ) : (n:ℝ)^3 ≤ 8 + 5*(n.descFactorial 3:ℝ) := by
  rcases n with _|n
  · norm_num [Nat.descFactorial]
  rcases n with _|n
  · norm_num [Nat.descFactorial]
  rcases n with _|n
  · norm_num [Nat.descFactorial]
  simp only [Nat.descFactorial_succ,Nat.succ_sub_succ_eq_sub,Nat.sub_zero,Nat.descFactorial_zero,mul_one,
    Nat.cast_mul,Nat.cast_add_one]
  nlinarith [sq_nonneg (n:ℝ),pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 3,Nat.cast_nonneg (α:=ℝ) n]


private theorem pointwise_cube (h : normalizedCounting) (u : ℝ) :
    ((ordinates h).twoSidedCount u)^3 ≤ 64 + 40*(signedTuple h majorant3 |u|).re := by
  classical
  let Y := ordinates h
  let S := (Y.prefixSites (|u|+1)).filter (fun i => |Y.y i - (|u|)|≤1)
  have hp {i : ℕ} (hi : |Y.y i - (|u|)|≤1) : i∈S :=
    Finset.mem_filter.mpr ⟨(Y.mem_prefix _ _).mpr (by linarith [(abs_le.mp hi).2]),hi⟩
  have hS : Y.unitSites u ⊆ S := by
    intro i hi
    obtain ⟨hl,hr⟩ := Y.mem_unitSites.mp hi
    apply hp
    rcases le_total 0 u with h'|h'
    · rw [abs_of_nonneg h'];exact abs_le.mpr ⟨by linarith,by linarith⟩
    · rw [abs_of_nonpos h'];exact abs_le.mpr ⟨by linarith [Y.positive i],by linarith⟩
  have hT : Y.unitSites (-u-1) ⊆ S := by
    intro i hi
    obtain ⟨hl,hr⟩ := Y.mem_unitSites.mp hi
    apply hp
    rw [abs_of_nonpos (by linarith [Y.positive i] : u≤0)]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hN : Y.twoSidedCount u ≤ 2*(S.card:ℝ) := by
    unfold W10.Ordinates.twoSidedCount
    linarith [Nat.cast_le (α:=ℝ).mpr (Finset.card_le_card hS),Nat.cast_le (α:=ℝ).mpr (Finset.card_le_card hT)]
  let e : S ↪ FullSigned := ⟨fun p => .inr (true,p.val),fun p q hpq => Subtype.ext (Prod.mk.inj (Sum.inr.inj hpq)).2⟩
  let E (l : Fin 3 ↪ S) := l.trans e
  have hE : Function.Injective E := by
    intro a b hab;apply Function.Embedding.ext;intro i;exact e.injective (DFunLike.congr_fun hab i)
  let W (l : Fin 3 ↪ FullSigned) := ∏ i,momentWeight 3 (fullSignedLocation h (l i)-|u|)
  have hL := (Classical.choose_spec (polynomial_compact_budget h |u| (abs_nonneg u)) |u| (by simp)).1
  obtain ⟨K,hK,hF⟩ := schwartz_product_decay majorant3 4
  have hsum := (all_tuple_bound _ _ hK hF hL).1
  have hW : Summable W := by
    apply Complex.summable_ofReal.mp
    simpa only [W,majorant3,W8.cellTensor_apply,momentMajorant_apply,Complex.ofReal_prod] using hsum
  have hsmall (l : Fin 3 ↪ S) : 1 ≤ W (E l) := by
    change 1 ≤ ∏ i,momentWeight 3 (Y.y (l i).val-|u|)
    calc 1 = ∏ _i : Fin 3,(1:ℝ) := by simp
         _ ≤ _ := Finset.prod_le_prod₀ (by intros;norm_num) (fun i _ => momentWeight_lower_radius_one (by decide) (Finset.mem_filter.mp (l i).property).2)
  have hb := Summable.tsum_le_tsum_of_inj (f := fun _ : Fin 3 ↪ S => (1:ℝ)) (g:=W) E hE
    (fun l _ => Finset.prod_nonneg (fun _ _ => momentWeight_nonneg _ _)) hsmall (hasSum_fintype _).summable hW
  have he : (signedTuple h majorant3 |u|).re = ∑' l,W l := by
    unfold signedTuple tupleSum
    simp_rw [majorant3,W8.cellTensor_apply,momentMajorant_apply,← Complex.ofReal_prod,← Complex.ofReal_tsum,Complex.ofReal_re]
    rfl
  rw [he]
  have hb' : (S.card.descFactorial 3:ℝ) ≤ ∑' l,W l := by simpa [tsum_fintype] using hb
  have hp' : 0≤Y.twoSidedCount u := by unfold W10.Ordinates.twoSidedCount;positivity
  have hn := pow_le_pow_left₀ hp' hN 3
  change (Y.twoSidedCount u)^3 ≤ _
  nlinarith [cube_factorial S.card]

/-- Convert a pointwise bound by a reflected test into an averaged two-sided
bound.  Limits are along all positive real heights, and the bounded-height
remainder is controlled by local integrability. -/
theorem symmetric_moment_of_signed_test {n : ℕ} (h : normalizedCounting)
    (F : SchwartzMap (Coordinates n) ℂ) {a : ℂ} (hlim : Tendsto (signedTest h F) atTop (𝓝 a))
    (q : ℝ → ℝ) (hq : ∀ u, 0≤q u) (hIq : ∀ b c, IntervalIntegrable q volume b c)
    {A B : ℝ} (hA : 0≤A) (hB' : 0≤B)
    (hbound : ∀ u, q u ≤ A+B*(signedTuple h F |u|).re) :
    ∃ C : ℝ, ∀ Z : ℝ, 1≤Z → (∫u in (-Z)..Z,q u)≤C*(Z+1) := by
  let f (u : ℝ) := (signedTuple h F u).re
  let C := 2*(A+B*(‖a‖+1))
  have hC : 0≤C := by dsimp [C];positivity
  have hlarge : ∀ᶠ Z : ℝ in atTop, (∫ u in (-Z)..Z,q u) ≤ C*Z := by
    filter_upwards [eventually_ge_atTop (1:ℝ),hlim.norm.eventually_lt_const (show ‖a‖<‖a‖+1 by linarith)] with Z hZ hz
    have hp : 0<Z := by linarith
    have hI := signed_compact_integrable h F Z hp.le
    have hI' : IntervalIntegrable f volume 0 Z := (intervalIntegrable_iff_integrableOn_Ioc_of_le hp.le).mpr hI.re
    let g (u : ℝ) := A+B*f u
    have hG : IntervalIntegrable g volume 0 Z := intervalIntegrable_const.add (hI'.const_mul B)
    have hneg : IntervalIntegrable (fun u => g (-u)) volume (-Z) 0 := by
      simpa using (IntervalIntegrable.iff_comp_neg (by finiteness)).mp hG.symm
    have hleft := intervalIntegral.integral_mono_on (show -Z≤0 by linarith) (hIq (-Z) 0) hneg
      (fun u hu => by simpa only [abs_of_nonpos hu.2,g,f] using hbound u)
    have hright := intervalIntegral.integral_mono_on hp.le (hIq 0 Z) hG
      (fun u hu => by simpa only [abs_of_nonneg hu.1,g,f] using hbound u)
    rw [intervalIntegral.integral_comp_neg,neg_zero,neg_neg] at hleft
    have hi : (∫u in (0:ℝ)..Z,f u) ≤ (‖a‖+1)*Z := by
      change ‖(∫u in Set.Ioc 0 Z, signedTuple h F u)/(Z:ℂ)‖<‖a‖+1 at hz
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_lt_iff₀ hp] at hz
      rw [intervalIntegral.integral_of_le hp.le]
      change (∫ u in Ioc 0 Z,(signedTuple h F u).re) ≤ _
      rw [←RCLike.re_eq_complex_re,integral_re hI]
      exact (Complex.re_le_norm _).trans hz.le
    rw [←intervalIntegral.integral_add_adjacent_intervals (hIq (-Z) 0) (hIq 0 Z)]
    have hg : (∫u in (0:ℝ)..Z,g u) = Z*A+B*(∫u in (0:ℝ)..Z,f u) := by
      rw [show g=fun u => A+B*f u from rfl,intervalIntegral.integral_add intervalIntegrable_const (hI'.const_mul B),
        intervalIntegral.integral_const,intervalIntegral.integral_const_mul,sub_zero,smul_eq_mul]
    rw [hg] at hleft hright
    dsimp only [C]
    nlinarith [mul_le_mul_of_nonneg_left hi hB']
  obtain ⟨B,hB⟩ := eventually_atTop.mp hlarge
  let T := max 1 B
  have hT : 1≤T := le_max_left _ _
  refine ⟨C*(T+1),?_⟩
  intro Z hZ
  by_cases h : T≤Z
  · have hh := hB Z ((le_max_right _ _).trans h)
    have ht : Z ≤ (T+1)*(Z+1) := by nlinarith [mul_nonneg (show 0≤T by linarith) (show 0≤Z by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left ht hC]
  · have hz : Z≤T := le_of_not_ge h
    have hn : ∀ᵐ u : ℝ ∂volume.restrict (Ioc (-T) T), 0≤q u := ae_of_all _ hq
    have hh := intervalIntegral.integral_mono_interval (c:=-T) (d:=T) (neg_le_neg hz) (show -Z≤Z by linarith) hz hn (hIq (-T) T)
    have ht := hB T (le_max_right _ _)
    apply (hh.trans ht).trans
    have hcomp : T≤(T+1)*(Z+1) := by nlinarith [mul_nonneg (show 0≤T by linarith) (show 0≤Z by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hcomp hC]

/-- One finite limit for the explicit order-three strict test suffices. The
proof includes absolute summability on compact center windows and all
multiplicities of the signed family, with no local counting hypothesis. -/
theorem momentThree_of_signed_test (h : normalizedCounting) {a : ℂ}
    (h3 : Tendsto (signedTest h (W8.cellTensor (momentMajorant 3 (by decide)) 2)) atTop (𝓝 a)) :
    MomentThree (ordinates h) := by
  exact symmetric_moment_of_signed_test h majorant3 h3 _ (fun u => by
    dsimp [W10.Ordinates.twoSidedCount];positivity) (ordinates h).integrable_twoSided_cubes
    (by norm_num) (by norm_num) (pointwise_cube h)

#print axioms momentThree_of_signed_test
end Work2.Arithmetic
