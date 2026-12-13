module

public import Work2.FactorialSummability
public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic

@[expose] public section

/-! Weighted cell norm from Appendix B.1. The finite tail here is qualitative for an
arbitrary Schwartz function. The displayed coordinatewise majorant also accepts an
explicit Schwartz decay bound from an individual test. -/
noncomputable section
open Set Filter
open scoped BigOperators Topology
namespace Work2.Arithmetic
open Model

def unitCell {n : ℕ} (j : Fin n → ℤ) : Set (Coordinates n) :=
  {x | ∀ i, x i ∈ Icc (j i : ℝ) (j i + 1)}

def logWeight (j : ℤ) := 1 + Real.log (2 + |(j:ℝ)|)
def tailWeight (j : ℤ) := 16 / (1 + |(j:ℝ)|)^2

theorem logWeight_nonneg (j : ℤ) : 0 ≤ logWeight j := by
  unfold logWeight
  linarith [Real.log_nonneg (show (1:ℝ) ≤ 2+|(j:ℝ)| by linarith [abs_nonneg (j:ℝ)])]

theorem coordinate_decay (j : ℤ) (x : ℝ) (hx : x ∈ Icc (j:ℝ) (j+1)) :
    (1+‖x‖)^(-(3:ℝ)) * logWeight j ≤ tailWeight j := by
  have hja : |(j:ℝ)| ≤ |x| + 1 := by
    rcases abs_cases (j:ℝ) with ⟨h,_⟩|⟨h,_⟩ <;> rw [h] <;> linarith [hx.1,hx.2,le_abs_self x,neg_le_abs x]
  have hj : 0 < 1 + |(j:ℝ)| := by positivity
  have hxp : 0 < 1 + |x| := by positivity
  have hlog := Real.log_le_sub_one_of_pos (show 0<2+|(j:ℝ)| by positivity)
  have hpow := pow_le_pow_left₀ hj.le (show 1+|(j:ℝ)| ≤ 2*(1+|x|) by linarith [abs_nonneg x]) 3
  rw [Real.norm_eq_abs,Real.rpow_neg hxp.le,show (1+|x|)^(3:ℝ) = (1+|x|)^3 by simpa using Real.rpow_natCast (1+|x|) 3,inv_mul_eq_div]
  unfold logWeight tailWeight
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h1 := mul_le_mul_of_nonneg_right (show 1+Real.log (2+|(j:ℝ)|) ≤ 2*(1+|(j:ℝ)|) by
    linarith [abs_nonneg (j:ℝ)]) (sq_nonneg (1+|(j:ℝ)|))
  nlinarith

theorem tailWeight_summable : Summable tailWeight := by
  have h := ((Real.summable_one_div_int_pow (p:=2)).mpr (by decide)).mul_left 16
  apply Summable.of_norm_bounded_eventually h
  filter_upwards [eventually_cofinite_ne (0:ℤ)] with j hj
  have hne : (j:ℝ) ≠ 0 := by exact_mod_cast hj
  rw [Real.norm_of_nonneg (by unfold tailWeight; positivity), mul_one_div]
  apply div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_ne_zero hne)
  nlinarith [sq_abs (j:ℝ),abs_nonneg (j:ℝ)]

theorem product_tail_summable (n : ℕ) : Summable (fun j : Fin n → ℤ => ∏ i, tailWeight (j i)) := by
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    apply (Fin.consEquiv (fun _ : Fin (n+1) => ℤ)).summable_iff.mp
    have hn (j : ℤ) : 0 ≤ tailWeight j := by unfold tailWeight; positivity
    have hh := tailWeight_summable.mul_of_nonneg ih hn (fun j => Finset.prod_nonneg fun _ _ => hn _)
    exact hh.congr (fun j => by simp [Fin.prod_univ_succ])

def cellMass {n : ℕ} (F : Coordinates n → ℂ) (j : Fin n → ℤ) : ℝ :=
  sSup ((fun x => ‖F x‖ * ∏ i, logWeight (j i)) '' unitCell j)

theorem weighted_cell_summable {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) :
    Summable (cellMass F) := by
  obtain ⟨K,hK,hF⟩ := schwartz_product_decay F 3
  apply Summable.of_norm_bounded ((product_tail_summable n).mul_left K)
  intro j
  have hnon : (unitCell j).Nonempty := ⟨fun i => j i,fun i => ⟨le_rfl, by linarith⟩⟩
  have hh (x : Coordinates n) (hx : x ∈ unitCell j) :
      ‖F x‖ * ∏ i, logWeight (j i) ≤ K * ∏ i, tailWeight (j i) := by
    calc
      _ ≤ (K * ∏ i, (1+‖x i‖)^(-(3:ℝ))) * ∏ i, logWeight (j i) :=
        mul_le_mul_of_nonneg_right (by simpa only [Nat.cast_ofNat] using hF x)
          (Finset.prod_nonneg fun i _ => logWeight_nonneg _)
      _ ≤ _ := by
        rw [mul_assoc, ← Finset.prod_mul_distrib]
        exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
          (fun i _ => mul_nonneg (by positivity) (logWeight_nonneg _))
          (fun i _ => coordinate_decay _ _ (hx i))) hK
  have hB : BddAbove ((fun x => ‖F x‖ * ∏ i, logWeight (j i)) '' unitCell j) :=
    ⟨_,by rintro _ ⟨x,hx,rfl⟩; exact hh x hx⟩
  have h0 : 0 ≤ cellMass F j := by
    obtain ⟨x,hx⟩ := hnon
    exact (mul_nonneg (norm_nonneg (F x)) (Finset.prod_nonneg fun i _ => logWeight_nonneg _)).trans
      (le_csSup hB ⟨x,hx,rfl⟩)
  rw [Real.norm_of_nonneg h0]
  exact csSup_le (hnon.image _) (by rintro _ ⟨x,hx,rfl⟩; exact hh x hx)

theorem weighted_finite_tail {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Fin n → ℤ), (∑' j : {j // j ∉ T}, cellMass F j.val) < ε := by
  have hh := (tendsto_order.1 (tendsto_tsum_compl_atTop_zero (cellMass F))).2 ε hε
  exact hh.exists

end Work2.Arithmetic
