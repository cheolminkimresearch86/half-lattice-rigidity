module

public import W12ExplicitCount

@[expose] public section

/-! A direct integer cutoff from a positive rational accuracy. The polynomial
part handles the explicit counting error. The exponential part handles the
change from the RvM physical main term to the frozen unfolding. -/
noncomputable section
open Set Filter
namespace Work2.Arithmetic.CountBridge
open Work2.Arithmetic Work2.W10

def countExponent (eps : ℚ) : ℕ := ⌈max 4 (20/eps)⌉₊
def countHeightCutoff (eps : ℚ) : ℕ := max ⌈100000000000000/eps⌉₊ (3^countExponent eps)
def countPeriodCutoff (eps : ℚ) : ℕ := countHeightCutoff eps ^ 2

theorem explicit_work2_count (rh : RiemannHypothesis) {T : ℝ} (ht : 10≤T) :
    |countedAtHeight T - T/(2*Real.pi)*Real.log (T/(2*Real.pi*Real.exp 1))| ≤
      1000000000000*Real.log T := by
  rw [actual_countedAtHeight rh (by linarith),←countMain_printed (by linarith)]
  exact actual_explicit_cumulative T ht

theorem height_cutoff_accuracy (rh : RiemannHypothesis) (eps : ℚ) (he : 0<eps)
    {T : ℝ} (hT : (countHeightCutoff eps:ℝ)≤T) :
    |(Fintype.card (BaseLabel (phi T)):ℝ)/phi T-1| ≤ eps := by
  have he' : 0<(eps:ℝ) := by exact_mod_cast he
  let n := countExponent eps
  have hn : (max 4 (20/eps):ℚ)≤(n:ℚ) := Nat.le_ceil _
  have hnR : max 4 (20/(eps:ℝ))≤(n:ℝ) := by exact_mod_cast hn
  have hp : (3:ℝ)^n ≤ T := by
    exact (show (3:ℝ)^n≤(countHeightCutoff eps:ℝ) by exact_mod_cast (le_max_right _ (3^n))).trans hT
  have hT10 : 10≤T := by
    have hn4 : (4:ℕ)≤n := by exact_mod_cast (le_max_left _ _).trans hn
    exact (show 10≤(3:ℝ)^4 by norm_num).trans ((pow_le_pow_right₀ (by norm_num) hn4).trans hp)
  have ht0 : 0<T := by linarith
  have hl : 1≤Real.log T := by
    rw [←Real.log_exp 1];exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
  have hl0 : 0<Real.log T := by linarith
  have hNP : (100000000000000/(eps:ℝ))≤T := by
    have hn' : (100000000000000/eps:ℚ)≤(⌈100000000000000/eps⌉₊:ℚ) := Nat.le_ceil _
    exact (show 100000000000000/(eps:ℝ)≤(⌈100000000000000/eps⌉₊:ℝ) by exact_mod_cast hn').trans
      ((show (⌈100000000000000/eps⌉₊:ℝ)≤(countHeightCutoff eps:ℝ) by exact_mod_cast (le_max_left _ (3^n))).trans hT)
  have hbig := (div_le_iff₀ he').mp hNP
  have hlog3 : 1≤Real.log 3 := by rw [←Real.log_exp 1];exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
  have hNt : (n:ℝ)≤Real.log T := by
    have hs := Real.log_le_log (by positivity : 0<(3:ℝ)^n) hp
    rw [Real.log_pow] at hs
    exact (le_mul_of_one_le_right (Nat.cast_nonneg n) hlog3).trans hs
  have hlogbig := (div_le_iff₀ he').mp (((le_max_right 4 (20/(eps:ℝ))).trans hnR).trans hNt)
  let L := Zeta23.Ncount 0 1
  have hlow : (L:ℝ) ≤ 2000000000 := by
    have H := Zeta23.WeilEF.zeta_local_zero_count_explicit 0
    norm_num at H
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have hcount := actual_explicit_cumulative T hT10
  have had : (Zeta23.Ncount 0 T:ℝ)=(L:ℝ)+(Fintype.card (BaseLabel (phi T)):ℝ) := by
    rw [base_card_as_strip rh (by linarith),stripCount_eq_Ncount]
    exact_mod_cast Zeta23.Ncount_add (by norm_num : (0:ℝ)≤1) (by linarith : 1≤T)
  let d := (Real.log (2*Real.pi)+1)/(2*Real.pi)
  have hmain : countMain T=phi T-T*d := by rw [countMain,phi,Real.log_div ht0.ne' (by positivity)];dsimp only [d];ring
  have hpi := Real.pi_pos
  have hd : 0≤d := div_nonneg (by linarith [Real.log_nonneg (by linarith [Real.pi_gt_three] : 1≤2*Real.pi)]) (by positivity)
  rw [hmain] at hcount
  have herr : |(Fintype.card (BaseLabel (phi T)):ℝ)-phi T|≤1002000000000*Real.log T+T*d := by
    apply abs_le.mpr
    obtain ⟨h1,h2⟩ := abs_le.mp hcount
    constructor <;> nlinarith [mul_nonneg ht0.le hd,Nat.cast_nonneg (α:=ℝ) L]
  have hphi : 0<phi T := by unfold phi;positivity
  rw [div_sub_one hphi.ne',abs_div,abs_of_pos hphi,div_le_iff₀ hphi]
  apply herr.trans
  unfold phi;dsimp only [d]
  have hlp := Real.log_le_sub_one_of_pos (by positivity : 0<2*Real.pi)
  have h2 : Real.log (2*Real.pi)+1 ≤ ((eps:ℝ)*Real.log T)/2 := by linarith [Real.pi_lt_four]
  have h1 : (2*Real.pi)*1002000000000 ≤ ((eps:ℝ)*T)/2 := by linarith [Real.pi_lt_four]
  have HH := add_le_add (mul_le_mul_of_nonneg_right h1 hl0.le) (mul_le_mul_of_nonneg_right h2 ht0.le)
  field_simp
  nlinarith only [HH]

theorem period_cutoff_accuracy (rh : RiemannHypothesis) (eps : ℚ) (he : 0<eps)
    {V : ℝ} (hV : (countPeriodCutoff eps:ℝ)≤V) :
    |(Fintype.card (BaseLabel V):ℝ)/V-1| ≤ eps := by
  let P : ℝ := countHeightCutoff eps
  have hp : 0≤P := Nat.cast_nonneg _
  have hphi : phi P≤V := by
    have h0 : P^2≤V := by simpa only [P,countPeriodCutoff,Nat.cast_pow] using hV
    by_cases h : P=0
    · simpa [phi,h] using h0
    have hpos := lt_of_le_of_ne hp (Ne.symm h)
    have hdiv := Real.log_le_sub_one_of_pos hpos
    rw [phi,div_le_iff₀ (by positivity)]
    have H := mul_le_mul_of_nonneg_left (show Real.log P≤P by linarith) hp
    nlinarith [le_mul_of_one_le_right (sq_nonneg P) (by linarith [Real.pi_gt_three] : 1≤2*Real.pi),
      mul_le_mul_of_nonneg_right h0 (show 0≤2*Real.pi by positivity)]
  obtain ⟨B,hB,hPB⟩ := ((phi_infty.eventually_ge_atTop V).and (eventually_ge_atTop P)).exists
  obtain ⟨T,hT,e⟩ := intermediate_value_Icc hPB (f:=phi) (Real.continuous_mul_log.div_const _).continuousOn ⟨hphi,hB⟩
  exact e ▸ height_cutoff_accuracy rh eps he hT.1

#print axioms explicit_work2_count
#print axioms height_cutoff_accuracy
#print axioms period_cutoff_accuracy
end Work2.Arithmetic.CountBridge
