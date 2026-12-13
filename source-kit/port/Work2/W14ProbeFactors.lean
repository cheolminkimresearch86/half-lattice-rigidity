module

public import Work2.W14BumpRate
public import Work2.W8RationalProbes

@[expose] public section

/-! Separable decay estimates for the factors of the seventeen rational probes.
For anchored statistics we transfer one sixth-order weight from the anchor
to each of its other coordinates. -/
noncomputable section
namespace Work2.W8
open Model Quantitative Cutoffs QuantWindows Band

def probeWeight (x : ℝ) := 1 / (1+|x|)^6

theorem probeWeight_nonneg (x : ℝ) : 0 ≤ probeWeight x := by
  unfold probeWeight
  positivity

theorem probeWeight_rpow (x : ℝ) : (1+‖x‖)^(-(6:ℝ)) = probeWeight x := by
  rw [Real.norm_eq_abs,Real.rpow_neg (by positivity),
    show (6:ℝ) = ((6:ℕ):ℝ) by norm_num,Real.rpow_natCast,←one_div]
  rfl

theorem probeWeight_transfer (x y : ℝ) : probeWeight x * probeWeight (y-x) ≤ probeWeight y := by
  have h := abs_add_le (y-x) x
  rw [sub_add_cancel] at h
  unfold probeWeight
  rw [div_mul_div_comm,one_mul,←mul_pow]
  refine one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 6)
  nlinarith [mul_nonneg (abs_nonneg x) (abs_nonneg (y-x))]

theorem paperAnchor_probeWeight (n : ℕ) {d : ℚ} (hd : 0 < d) (x : ℝ) :
    ‖paperAnchor d (by exact_mod_cast hd) x‖ ≤ (anchorBudgetQ (6*n) d:ℝ) * probeWeight x^n := by
  simpa only [probeWeight,div_pow,one_pow,←pow_mul,mul_one_div] using paperAnchor_budget (6*n) hd x

theorem chi_probeWeight {a : ℚ} (ha : 0 < a) (x : ℝ) :
    chi ((a:ℝ)*x) ≤ (decayBudgetQ 6 a:ℝ) * probeWeight x := by
  simpa only [probeWeight,mul_one_div] using chi_budget 6 ha x

theorem cellMajorant_probeWeight (x : ℝ) :
    ‖cellMajorant x‖ ≤ (2 * (decayBudgetQ 6 (1/1000):ℝ)) * probeWeight x := by
  rw [cellMajorant_apply, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cellWeight_nonneg x),
    cellWeight,mul_assoc 2]
  have hc := chi_probeWeight (show (0:ℚ)<1/1000 by norm_num) x
  rw [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,one_div,inv_mul_eq_div] at hc
  apply mul_le_mul _ hc (chi_nonneg _) (by norm_num)
  have hs := pow_le_one₀ (abs_nonneg _) (abs_sineKernel_le_one (3*x/8)) (n:=2)
  rw [sq_abs] at hs
  linarith

theorem centralPhysical_probeWeight {t : ℚ} (ht : 0<t) (hu : t≤1/16) (x : ℝ) :
    ‖centralPhysical t (by exact_mod_cast ht) x‖ ≤
      (2 * (inverseBudgetQ 6 (2*(t/4)):ℝ)) * probeWeight x := by
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hu' : (t:ℝ) ≤ 1/16 := by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using! (show (t:ℝ)≤((1/16:ℚ):ℝ) by exact_mod_cast hu)
  have hr : 0 < 1-5*(t:ℝ)/4 := by linarith
  rw [centralPhysical,physicalTest_apply,inverse_window,inverse_box hr,norm_mul,
    norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (show 0<2*(1-5*(t:ℝ)/4) by positivity),mul_assoc 2 (inverseBudgetQ 6 (2*(t/4)):ℝ)]
  apply mul_le_mul _ _ (norm_nonneg _) (by norm_num)
  · apply (mul_le_of_le_one_right (show 0 ≤ 2*(1-5*(t:ℝ)/4) by positivity) (abs_sineKernel_le_one _)).trans
    linarith
  · have he := base_inverse_budget 6 (show (0:ℚ)<2*(t/4) by positivity) x
    have hh : inverse (paperKernel ((t:ℝ)/4) (by positivity)).density x =
        inverse baseKernel.density (2*((t:ℝ)/4)*x) :=
      inverse_scaleKernel baseKernel (2*((t:ℝ)/4)) (by positivity) x
    rw [hh,probeWeight,mul_one_div]
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using he

private theorem tripleS_abs (u v : ℝ) : |tripleS u v| ≤ 1 := by
  rw [tripleS,abs_mul,abs_mul]
  exact (mul_le_of_le_one_right (by positivity) (abs_sineKernel_le_one _)).trans
    ((mul_le_of_le_one_right (by positivity) (abs_sineKernel_le_one _)).trans (abs_sineKernel_le_one _))

theorem probeTriple_probeWeight (r : ℝ) {a : ℚ} (ha : 0 < a) (z : Coordinates 2) :
    |probeTriple r a z| ≤
      (decayBudgetQ 6 a:ℝ) * probeWeight (z 0) * ((decayBudgetQ 6 a:ℝ) * probeWeight (z 1)) := by
  rw [probeTriple,abs_mul,abs_of_nonneg (mul_nonneg (chi_nonneg _) (chi_nonneg _))]
  exact (mul_le_of_le_one_left (mul_nonneg (chi_nonneg _) (chi_nonneg _)) (tripleS_abs _ _)).trans
    (mul_le_mul (chi_probeWeight ha _) (chi_probeWeight ha _) (chi_nonneg _)
      ((chi_nonneg _).trans (chi_probeWeight ha _)))

private theorem v_prod_le {n : ℕ} (x : Coordinates n) (L : ℝ) : ∏ i,v (x i/L) ≤ 1 := by
  simpa using Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _ => v_nonneg (x i/L))
    (fun i _ => v_le_one (x i/L))

theorem windowFormula_abs {t : ℝ} (ht : 0<t) (hu : t≤1/16) (i : WindowTag)
    (x : Coordinates i.order) : |windowFormula t ht i x| ≤ 2 := by
  have h := inner_mark_le_one ht (by linarith)
  cases i with
  | density =>
    change Coordinates 2 at x
    change |w (x 0 / Lscale t) * w (x 1 / Lscale t)| ≤ 2
    rw [abs_of_nonneg (mul_nonneg (w_nonneg _) (w_nonneg _))]
    exact (mul_le_of_le_one_right (w_nonneg _) ((w_le_v _).trans (v_le_one _))).trans
      ((w_le_v _).trans ((v_le_one _).trans (by norm_num)))
  | mean =>
    change Coordinates 2 at x
    change |weightedEdge QuantWindows.v (innerPolynomial t ht) (Lscale t) (x 0) (x 1)| ≤ 2
    exact (weightedEdge_bound h).trans
      ((mul_le_of_le_one_right (v_nonneg _) (v_le_one _)).trans ((v_le_one _).trans (by norm_num)))
  | difference =>
    exact ((mark_pair_envelope ht hu).2 x).trans (mul_le_of_le_one_right (by norm_num) (v_prod_le x _))
  | square d =>
    exact (weightedDiagram_bound d _ h x).trans ((v_prod_le x _).trans (by norm_num))

#print axioms centralPhysical_probeWeight
#print axioms windowFormula_abs
end Work2.W8
end
