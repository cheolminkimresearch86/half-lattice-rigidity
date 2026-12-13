module

public import Work2.W14ProbeFactors

@[expose] public section

/-! Executable rational bounds on the separable tails of the seventeen
probes. The analytic test can use choice, but the number K uses only
rational and integer arithmetic on the input and the finite tag. -/
namespace Work2.W8
open Model Quantitative Cutoffs QuantWindows Band

def rationalProbeK (t : ℚ) : CertificateTag → ℚ
  | .intensity => anchorBudgetQ 6 1
  | .cell i => (2*decayBudgetQ 6 (1/1000))^(i.val+1)
  | .triple =>
    let n := tripleAccuracyIndex t
    anchorBudgetQ 18 (tripleAnchorBand n) * (decayBudgetQ 6 (tripleA n))^2
  | .central => anchorBudgetQ 12 t * (2*inverseBudgetQ 6 (2*(t/4)))
  | .window i => 2 * (decayBudgetQ 6 (windowTaperQ t))^i.order

theorem rationalProbeK_nonneg {t : ℚ} (ht : 0<t) (i : CertificateTag) :
    0 ≤ rationalProbeK t i := by
  cases i with
  | intensity => exact anchorBudgetQ_nonneg _ (by norm_num : (0:ℚ)<1)
  | cell i => exact pow_nonneg (mul_nonneg (by norm_num : (0:ℚ)≤2) (decayBudgetQ_nonneg _ _)) _
  | triple =>
    have hB : 0 < tripleAnchorBand (tripleAccuracyIndex t) := by
      exact_mod_cast (triple_parameters_at (tripleAccuracyIndex t)).2.2.2.2.1
    exact mul_nonneg (anchorBudgetQ_nonneg _ hB) (sq_nonneg _)
  | central =>
    exact mul_nonneg (anchorBudgetQ_nonneg _ ht)
      (mul_nonneg (by norm_num : (0:ℚ)≤2) (inverseBudgetQ_nonneg _ _))
  | window i => exact mul_nonneg (by norm_num : (0:ℚ)≤2) (pow_nonneg (decayBudgetQ_nonneg _ _) _)

noncomputable section

private theorem product_weights {n : ℕ} {x : Coordinates n} {a : ℝ}
    (g : Fin n → ℂ) (hg : ∀ j, ‖g j‖ ≤ a * probeWeight (x j)) :
    ‖∏ j, g j‖ ≤ a^n * ∏ j, probeWeight (x j) := by
  rw [norm_prod]
  apply (Finset.prod_le_prod₀ (fun j _ => norm_nonneg (g j)) (fun j _ => hg j)).trans_eq
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

private theorem triple_weights (n : ℕ) (x : Coordinates 3) :
    ‖tripleTest (tripleR n) (tripleA n) (tripleAnchorBand n) (triple_parameters_at n).2.2.2.1
       (triple_parameters_at n).2.2.2.2.1 x‖ ≤
     (anchorBudgetQ 18 (tripleAnchorBand n):ℝ) * (decayBudgetQ 6 (tripleA n):ℝ)^2 *
       ∏ j, probeWeight (x j) := by
  have ha : 0 < tripleA n := by exact_mod_cast (triple_parameters_at n).2.2.2.1
  have hB : 0 < tripleAnchorBand n := by exact_mod_cast (triple_parameters_at n).2.2.2.2.1
  have h₀ : 0 ≤ (anchorBudgetQ 18 (tripleAnchorBand n):ℝ) := by exact_mod_cast anchorBudgetQ_nonneg 18 hB
  rw [tripleTest_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,Fin.prod_univ_three]
  have h1 := paperAnchor_probeWeight 3 hB (x 0)
  have h2 := probeTriple_probeWeight (tripleR n) ha (anchorChart x).2
  apply (mul_le_mul h1 h2 (abs_nonneg _) ((norm_nonneg _).trans h1)).trans
  let A := (anchorBudgetQ 18 (tripleAnchorBand n):ℝ)
  let B := (decayBudgetQ 6 (tripleA n):ℝ)
  change A * probeWeight (x 0)^3 *
    (B * probeWeight (x 1-x 0) * (B * probeWeight (x 2-x 0))) ≤ _
  calc
    _ = A * B^2 * (probeWeight (x 0) * (probeWeight (x 0) * probeWeight (x 1-x 0)) *
        (probeWeight (x 0) * probeWeight (x 2-x 0))) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg h₀ (sq_nonneg _))
      exact mul_le_mul (mul_le_mul_of_nonneg_left (probeWeight_transfer _ _) (probeWeight_nonneg _))
        (probeWeight_transfer _ _) (mul_nonneg (probeWeight_nonneg _) (probeWeight_nonneg _))
        (mul_nonneg (probeWeight_nonneg _) (probeWeight_nonneg _))

private theorem central_weights {t : ℚ} (ht : 0<t) (hu : t≤1/16) (x : Coordinates 2) :
    ‖anchoredPair (paperAnchor t (by exact_mod_cast ht))
      (centralPhysical t (by exact_mod_cast ht)) x‖ ≤
    (anchorBudgetQ 12 t:ℝ) * (2*(inverseBudgetQ 6 (2*(t/4)):ℝ)) *
      ∏ j, probeWeight (x j) := by
  let A := (anchorBudgetQ 12 t:ℝ)
  let B := 2*(inverseBudgetQ 6 (2*(t/4)):ℝ)
  have h₀ : 0 ≤ A := by unfold A;exact_mod_cast anchorBudgetQ_nonneg 12 ht
  have h₁ : 0 ≤ B := mul_nonneg (by norm_num) (by exact_mod_cast inverseBudgetQ_nonneg 6 (2*(t/4)))
  rw [anchoredPair_apply,norm_mul,Fin.prod_univ_two]
  have h1 := paperAnchor_probeWeight 2 ht (x 0)
  have h2 := centralPhysical_probeWeight ht hu (x 1-x 0)
  apply (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)).trans
  change A * probeWeight (x 0)^2 * (B * probeWeight (x 1-x 0)) ≤ _
  calc
    _ = A * B * (probeWeight (x 0) * (probeWeight (x 0) * probeWeight (x 1-x 0))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (probeWeight_transfer _ _) (probeWeight_nonneg _)) (mul_nonneg h₀ h₁)

private theorem window_weights {t : ℚ} (ht : 0<t) (hu : t≤1/16) (i : WindowTag)
    (x : Coordinates i.order) :
    ‖windowBundle ht hu i x‖ ≤ 2 * (decayBudgetQ 6 (windowTaperQ t):ℝ)^i.order *
      ∏ j, probeWeight (x j) := by
  have ht' : 0<(t:ℝ) := by exact_mod_cast ht
  have hu' : (t:ℝ) ≤ 1/16 := by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using!
    (show (t:ℝ)≤((1/16:ℚ):ℝ) by exact_mod_cast hu)
  rw [windowBundle_formula,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc 2]
  refine mul_le_mul (windowFormula_abs ht' hu' i x) (product_weights _ ?_) (norm_nonneg _) (by norm_num)
  intro j
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (chi_nonneg _)]
  exact chi_probeWeight (windowTaperQ_pos ht) _

theorem rationalProbe_decay {t : ℚ} (ht : 0<t) (hu : t≤1/16) (i : CertificateTag) :
    0≤rationalProbeK t i ∧ ∀ x, ‖(rationalProbe ht hu i).test x‖ ≤
      (rationalProbeK t i:ℝ) * ∏ j,(1+‖x j‖)^(-(6:ℝ)) := by
  refine ⟨rationalProbeK_nonneg ht i,?_⟩
  intro x
  change ‖rationalTest ht hu i x‖ ≤ (rationalProbeK t i:ℝ) *
    ∏ j,(1+‖x j‖)^(-(6:ℝ))
  simp only [probeWeight_rpow]
  cases i with
  | intensity =>
    change Coordinates 1 at x
    change ‖intensityWitness x‖ ≤ (anchorBudgetQ 6 1:ℝ) * ∏ j,probeWeight (x j)
    rw [intensityWitness,cellTensor_apply,Fin.prod_univ_one,Fin.prod_univ_one]
    simpa only [Rat.cast_one,probeWeight,mul_one_div] using
      paperAnchor_budget 6 (show (0:ℚ)<1 by norm_num) (x 0)
  | cell i =>
    change Coordinates (i.val+1) at x
    change ‖cellTensor cellMajorant i.val x‖ ≤
      (((2*decayBudgetQ 6 (1/1000))^(i.val+1):ℚ):ℝ) * ∏ j,probeWeight (x j)
    rw [cellTensor_apply,Rat.cast_pow,Rat.cast_mul,Rat.cast_ofNat]
    exact product_weights _ (fun j => cellMajorant_probeWeight (x j))
  | triple =>
    rw [rationalProbeK,Rat.cast_mul,Rat.cast_pow]
    exact triple_weights (tripleAccuracyIndex t) x
  | central =>
    rw [rationalProbeK,Rat.cast_mul,Rat.cast_mul,Rat.cast_ofNat]
    exact central_weights ht hu x
  | window i =>
    rw [rationalProbeK,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow]
    exact window_weights ht hu i x

#print axioms rationalProbeK
#print axioms rationalProbe_decay
end
end Work2.W8
