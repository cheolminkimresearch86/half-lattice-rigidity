module

public import Work2.Suspension
public import Work2.AlternatingPlane
public import Work2.FactorialStatistics

@[expose] public section

/-! Absolute control of all coordinate samples through an entire suspension cell,
and reindexing by an arbitrary anchor site. -/
noncomputable section
open MeasureTheory Set SchwartzMap
open scoped Topology
namespace Work2.Suspension
open Model

private def weight (j : ℤ) : ℝ := 4/(1+|(j:ℝ)|)^2

private theorem weight_nn (j : ℤ) : 0 ≤ weight j := by unfold weight; positivity

private theorem weight_summable : Summable weight := by
  have h := ((Real.summable_one_div_int_pow (p:=2)).mpr (by decide)).mul_left 4
  apply Summable.of_norm_bounded_eventually h
  filter_upwards [Filter.eventually_cofinite_ne (0:ℤ)] with j hj
  rw [Real.norm_of_nonneg (weight_nn j)]
  have hj' : (j:ℝ) ≠ 0 := by exact_mod_cast hj
  dsimp [weight]
  rw [mul_one_div]
  apply div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_ne_zero hj')
  nlinarith [abs_nonneg (j:ℝ), sq_abs (j:ℝ)]

private theorem weight_sample {z : ℝ} (hz : z ∈ Icc 0 1) (j : ℤ) :
    (1+‖point z j‖)^(-(2:ℝ)) ≤ weight j := by
  have he : (j:ℝ) = 2*point z j-z := by unfold point; ring
  have h := abs_sub (2*point z j) z
  rw [← he, abs_mul, abs_of_nonneg hz.1, abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  rw [Real.norm_eq_abs,Real.rpow_neg (by positivity),Real.rpow_two,← one_div]
  unfold weight
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hb : (1+|(j:ℝ)|)^2 ≤ (2*(1+|point z j|))^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith [hz.2]) 2
  nlinarith

private theorem prod_weight_summable (n : ℕ) : Summable (fun s : Fin n → ℤ => ∏ i, weight (s i)) := by
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    apply (Fin.consEquiv (fun _ : Fin (n+1) => ℤ)).summable_iff.mp
    have h := weight_summable.mul_of_nonneg ih weight_nn (fun s => Finset.prod_nonneg fun i _ => weight_nn (s i))
    apply h.congr
    intro s
    simp [Fin.prod_univ_succ]

theorem grid_envelope {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) :
    ∃ W : (Fin n → ℤ) → ℝ, Summable W ∧ (∀ s, 0 ≤ W s) ∧
      ∀ z ∈ Icc (0:ℝ) 1, ∀ s, ‖F (fun k => point z (s k))‖ ≤ W s := by
  obtain ⟨K,hK,hF⟩ := schwartz_product_decay F 2
  refine ⟨_,(prod_weight_summable n).mul_left K,
    fun s => mul_nonneg hK (Finset.prod_nonneg (fun i _ => weight_nn (s i))),?_⟩
  intro z hz s
  exact (hF _).trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (fun _ _ => by positivity) (fun i _ => weight_sample hz (s i))) hK)

def offsetSites {n : ℕ} (j : Fin (n+1)) (q : Fin n → ℤ) : Fin (n+1) → ℤ :=
  j.insertNth (α:=fun _ => ℤ) 0 q

def anchoredSites {n : ℕ} (j : Fin (n+1)) : ((Fin n → ℤ) × ℤ) ≃ (Fin (n+1) → ℤ) where
  toFun p := fun k => offsetSites j p.1 k+p.2
  invFun s := (fun k => s (j.succAbove k)-s j,s j)
  left_inv p := by ext k <;> simp [offsetSites]
  right_inv s := by
    funext k
    refine j.succAboveCases ?_ (fun k => ?_) k
    · simp [offsetSites]
    · simp [offsetSites]

private def diagonal (n : ℕ) : ℝ →L[ℝ] Coordinates n :=
  ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ ℝ)

def gapSection {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) (s : Fin n → ℤ) (a : ℝ) : ℂ :=
  F (fun k => a+(s k:ℝ)/2)

theorem integrable_gapSection {n : ℕ} (j : Fin n) (F : SchwartzMap (Coordinates n) ℂ) (s : Fin n → ℤ) :
    Integrable (gapSection F s) := by
  have inj : Function.Injective (diagonal n) := by intro a b eq; exact congrFun eq j
  obtain ⟨K,hK,anti⟩ := (diagonal n).toLinearMap.injective_iff_antilipschitz.mp inj
  exact (compCLMOfAntilipschitz ℂ (diagonal n).hasTemperateGrowth anti
    (translated F (fun k => (s k:ℝ)/2))).integrable

def cellSample {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) (s : Fin n → ℤ) (z : ℝ) : ℂ :=
  F (fun k => point z (s k))

theorem continuous_cellSample {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) (s : Fin n → ℤ) :
    Continuous (cellSample F s) :=
  F.continuous.comp (continuous_pi fun k => by dsimp [point]; fun_prop)

theorem ae_phase_mem : ∀ᵐ z ∂phaseLaw, z ∈ Icc (0:ℝ) 1 := by
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with z hz
  exact ⟨hz.1.le,hz.2⟩

theorem summable_cell_norms {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) :
    Summable (fun s : Fin n → ℤ => ∫ z, ‖cellSample F s z‖ ∂phaseLaw) := by
  obtain ⟨W,hW,hn,hb⟩ := grid_envelope F
  apply Summable.of_norm_bounded hW
  intro s
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const (W s))
    (ae_phase_mem.mono fun z hz => hb z hz s)).trans_eq (by simp)

private theorem cell_reanchor_map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {n : ℕ} (j : Fin (n+1)) (F : SchwartzMap (Coordinates (n+1)) ℂ)
    (q : Fin n → ℤ) (g : ℂ → E) (hg : Integrable (fun t => g (gapSection F (offsetSites j q) t))) :
    (∑' a : ℤ, ∫ z, g (cellSample F (anchoredSites j (q,a)) z) ∂phaseLaw) =
      (2:ℝ) • ∫ t : ℝ, g (gapSection F (offsetSites j q) t) := by
  let G := fun t => g (gapSection F (offsetSites j q) t)
  have hi : Integrable (fun t : ℝ => G (t/2)) := hg.comp_div (by norm_num)
  have hc (a : ℤ) : (∫ z, g (cellSample F (anchoredSites j (q,a)) z) ∂phaseLaw) =
      ∫ z in (0:ℝ)..1, G ((z+a)/2) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    apply integral_congr_ae
    filter_upwards with z
    unfold cellSample G gapSection
    congr 2
    funext k
    change (z+((offsetSites j q k+a:ℤ):ℝ))/2 = _
    push_cast
    ring
  simp_rw [hc]
  rw [hi.hasSum_intervalIntegral_comp_add_int.tsum_eq, Measure.integral_comp_div G, abs_of_pos (by norm_num : (0:ℝ)<2) ]

theorem cell_reanchor {n : ℕ} (j : Fin (n+1)) (F : SchwartzMap (Coordinates (n+1)) ℂ)
    (q : Fin n → ℤ) :
    (∑' a : ℤ, ∫ z, cellSample F (anchoredSites j (q,a)) z ∂phaseLaw) =
      2 * ∫ t : ℝ, gapSection F (offsetSites j q) t := by
  simpa [Complex.real_smul] using cell_reanchor_map j F q id (integrable_gapSection j F _)

theorem summable_anchored_gap_norms {n : ℕ} (j : Fin (n+1)) (F : SchwartzMap (Coordinates (n+1)) ℂ) :
    Summable (fun q : Fin n → ℤ => ∫ a, ‖gapSection F (offsetSites j q) a‖) := by
  let D := fun s => ∫ z, ‖cellSample F s z‖ ∂phaseLaw
  have hs : Summable (fun p => D (anchoredSites j p)) :=
    (anchoredSites j).summable_iff.mpr (summable_cell_norms F)
  have hh := hs.prod
  have he (q : Fin n → ℤ) : (∑' a : ℤ, D (anchoredSites j (q,a))) =
      2 * ∫ t : ℝ, ‖gapSection F (offsetSites j q) t‖ := by
    simpa only [smul_eq_mul] using cell_reanchor_map j F q norm (integrable_gapSection j F _).norm
  change Summable (fun q => ∑' a : ℤ, D (anchoredSites j (q,a))) at hh
  simp_rw [he] at hh
  simpa only [← mul_assoc,one_div,inv_mul_cancel₀ (by norm_num : (2:ℝ)≠0), one_mul]
    using hh.mul_left (1/2:ℝ)

theorem summable_cell_weighted {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ)
    (A : (Fin n → ℤ) → ℂ) {B : ℝ} (hB : ∀ s, ‖A s‖ ≤ B) :
    Summable (fun s => A s * ∫ z, F (fun k => point z (s k)) ∂phaseLaw) := by
  apply Summable.of_norm_bounded ((summable_cell_norms F).mul_left B)
  intro s
  rw [norm_mul]
  exact mul_le_mul (hB _) (norm_integral_le_integral_norm _) (norm_nonneg _) ((norm_nonneg _).trans (hB s))

theorem summable_anchored_weighted {n : ℕ} (j : Fin (n+1)) (F : SchwartzMap (Coordinates (n+1)) ℂ)
    (A : (Fin (n+1) → ℤ) → ℂ) {B : ℝ} (hB : ∀ s, ‖A s‖ ≤ B) :
    Summable (fun q => A (offsetSites j q) * ∫ a, gapSection F (offsetSites j q) a) := by
  apply Summable.of_norm_bounded ((summable_anchored_gap_norms j F).mul_left B)
  intro q
  rw [norm_mul]
  exact mul_le_mul (hB _) (norm_integral_le_integral_norm _) (norm_nonneg _) ((norm_nonneg _).trans (hB (offsetSites j q)))

theorem integral_grid_anchored {n : ℕ} (j : Fin (n+1)) (F : SchwartzMap (Coordinates (n+1)) ℂ)
    (A : (Fin (n+1) → ℤ) → ℂ) {B : ℝ} (hB : ∀ s, ‖A s‖ ≤ B)
    (hs : ∀ s a, A (fun k => s k+a) = A s) :
    (∑' s : Fin (n+1) → ℤ, A s * ∫ z, F (fun k => point z (s k)) ∂phaseLaw) =
       2 * ∑' q : Fin n → ℤ, A (offsetSites j q) * ∫ t : ℝ, gapSection F (offsetSites j q) t := by
  let D := fun s : Fin (n+1) → ℤ => A s * ∫ z, cellSample F s z ∂phaseLaw
  have hD : Summable D := summable_cell_weighted F A hB
  have h : Summable (fun p => D (anchoredSites j p)) := (anchoredSites j).summable_iff.mpr hD
  change ∑' s, D s = _
  rw [← (anchoredSites j).tsum_eq, h.tsum_prod' (fun q => h.prod_factor q), ← tsum_mul_left]
  apply tsum_congr
  intro q
  have he (a : ℤ) : D (anchoredSites j (q,a)) =
      A (offsetSites j q) * ∫ z, cellSample F (anchoredSites j (q,a)) z ∂phaseLaw := by
    unfold D
    rw [show A (anchoredSites j (q,a)) = _ from hs (offsetSites j q) a]
  simp_rw [he,tsum_mul_left,cell_reanchor]
  ring

#print axioms grid_envelope
#print axioms summable_anchored_gap_norms
#print axioms cell_reanchor
#print axioms summable_anchored_weighted
#print axioms summable_cell_weighted
#print axioms integral_grid_anchored
end Work2.Suspension
