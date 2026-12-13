module

public import Work2.W9SignedWindows
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! Unrestricted one-point translated Schwartz correlations. The proof sums
occurrence labels, including repeated points, before averaging over centers. -/
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology
namespace Work2.W10.Ordinates

def centerMass (Y : Ordinates) (F : SchwartzMap ℝ ℂ) (V : ℝ) : ℂ :=
  ∫ u in Set.Ioc 0 V, ∑' p : SignedLabel, F (Y.signed p-u)

def centerExpectation (Y : Ordinates) (F : SchwartzMap ℝ ℂ) (V : ℝ) : ℂ := Y.centerMass F V/(V:ℂ)

private def term {E : Type*} [Zero E] (Y : Ordinates) (V : ℝ) (F : ℝ→E) (p : SignedLabel) (x : ℝ) : E :=
  (Set.Ico (Y.signed p-V) (Y.signed p)).indicator F x

private theorem term_apply {E : Type*} [Zero E] (Y : Ordinates) (V : ℝ) (F : ℝ→E) (p : SignedLabel) (x : ℝ) :
    Y.term V F p x = if p ∈ Y.signedWindow x (V+x) then F x else 0 := by
  unfold term Set.indicator
  simp only [mem_signedWindow,Set.mem_Ico]
  split_ifs <;> simp_all <;> linarith

private theorem indicator_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : Ordinates) (V : ℝ) (hV : 0≤V) (F : ℝ→E) (p : SignedLabel) :
    (∫ u in Set.Ioc 0 V,F (Y.signed p-u)) = ∫ x,Y.term V F p x := by
  change _ = ∫ x, (Set.Ico (Y.signed p-V) (Y.signed p)).indicator F x
  rw [integral_indicator measurableSet_Ico,← intervalIntegral.integral_of_le hV,
    intervalIntegral.integral_comp_sub_left,sub_zero,intervalIntegral.integral_of_le (by linarith),
    integral_Ioc_eq_integral_Ioo,integral_Ico_eq_integral_Ioo]

private theorem weighted_integrable (F : SchwartzMap ℝ ℂ) :
    Integrable (fun x : ℝ => (1+|x|)^2*‖F x‖) := by
  have h0 := F.integrable.norm (μ:=volume)
  have h1 := F.integrable_pow_mul volume 1
  have h2 := F.integrable_pow_mul volume 2
  convert (h0.add ((h1.const_mul 2).add h2)) using 1
  funext x
  simp only [Pi.add_apply,Pi.mul_apply,Real.norm_eq_abs,pow_one]
  ring

private theorem norm_term_sum (Y : Ordinates) (V : ℝ) (F : ℝ→ℂ) (x : ℝ) (s : Finset SignedLabel) :
    ∑ p ∈ s, ‖Y.term V F p x‖ ≤ ((Y.signedWindow x (V+x)).card:ℝ)*‖F x‖ := by
  classical
  calc
    _ = ((s.filter (·∈Y.signedWindow x (V+x))).card:ℝ)*‖F x‖ := by
      simp [term_apply,apply_ite norm,Finset.sum_ite,Finset.filter_filter]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact Nat.cast_le.mpr (Finset.card_le_card (fun _ h => (Finset.mem_filter.mp h).2))

private theorem signed_norm_summable (Y : Ordinates) (V : ℝ) (hV : 0≤V) (hg : Y.SignedCellGrowth)
    (F : SchwartzMap ℝ ℂ) : Summable (fun p => ∫ x,‖Y.term V F p x‖) := by
  obtain ⟨A,hA,hb⟩ := Y.window_difference hg
  let L := 1+Real.log (2+V)
  let W := fun x : ℝ => ((Y.prefixSites V).card:ℝ)*‖F x‖ + (A*L)*((1+|x|)^2*‖F x‖)
  have hW : Integrable W := (F.integrable.norm.const_mul _).add ((weighted_integrable F).const_mul _)
  have hi p : Integrable (Y.term V F p) := F.integrable.indicator measurableSet_Ico
  apply summable_of_sum_le (c:=∫ x,W x) (fun _ => integral_nonneg fun _ => norm_nonneg _)
  intro s
  rw [← integral_finsetSum _ (fun i _ => (hi i).norm)]
  apply integral_mono (integrable_finsetSum _ fun i _ => (hi i).norm) hW
  intro x
  apply (Y.norm_term_sum V F x s).trans
  have hh := (abs_le.mp (hb V hV x)).2
  calc _ ≤ (((Y.prefixSites V).card:ℝ) + A*(1+|x|)^2*L)*‖F x‖ :=
           mul_le_mul_of_nonneg_right (by dsimp [L];linarith) (norm_nonneg _)
       _ = _ := by dsimp [W];ring

theorem translated_norm_summable (Y : Ordinates) (V : ℝ) (hV : 0≤V) (hg : Y.SignedCellGrowth)
    (F : SchwartzMap ℝ ℂ) : Summable (fun p => ∫ u in Set.Ioc 0 V, ‖F (Y.signed p-u)‖) := by

  apply (Y.signed_norm_summable V hV hg F).congr
  intro p
  rw [Y.indicator_integral V hV (fun u => ‖F u‖) p]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  simp [term_apply,apply_ite norm]

theorem window_integral_identity (Y : Ordinates) (V : ℝ) (hV : 0≤V) (hg : Y.SignedCellGrowth)
    (F : SchwartzMap ℝ ℂ) :
    Y.centerMass F V = ∫ x, ((Y.signedWindow x (V+x)).card:ℂ) * F x := by
  classical
  have hnorm := Y.signed_norm_summable V hV hg F
  have hi p : Integrable (Y.term V F p) := F.integrable.indicator measurableSet_Ico
  have htrans (p : SignedLabel) :
      IntegrableOn (fun u => F (Y.signed p-u)) (Set.Ioc 0 V) :=
    (F.continuous.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hinorm := Y.translated_norm_summable V hV hg F
  rw [centerMass,←integral_tsum_of_summable_integral_norm htrans hinorm]
  simp_rw [Y.indicator_integral V hV F]
  rw [integral_tsum_of_summable_integral_norm hi hnorm]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change (∑' p, Y.term V F p x) = _
  rw [tsum_eq_sum (s:=Y.signedWindow x (V+x)) (fun p hp => by rw [term_apply,if_neg hp])]
  rw [Finset.sum_congr rfl (fun p hp => (Y.term_apply V F p x).trans (if_pos hp))]
  simp

private theorem measurable_window_card (Y : Ordinates) (V : ℝ) :
    Measurable (fun x : ℝ => ((Y.signedWindow x (V+x)).card:ℝ)) := by
  classical
  let f (p : SignedLabel) (x : ℝ) := Y.term V (fun _ => (1:ℝ)) p x
  have hf (p : SignedLabel) : Measurable (f p) := measurable_const.indicator measurableSet_Ico
  have he (x : ℝ) : (∑' p,f p x) = ((Y.signedWindow x (V+x)).card:ℝ) := by
    rw [tsum_eq_sum (s:=Y.signedWindow x (V+x)) (fun p hp => by simp only [f,term_apply,if_neg hp])]
    rw [Finset.sum_congr rfl (fun p hp => (Y.term_apply V (fun _ => (1:ℝ)) p x).trans (if_pos hp))]
    simp
  rw [← funext he]
  apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset SignedLabel))
    (fun s => Finset.measurable_sum s (fun p _ => hf p))
  apply tendsto_pi_nhds.mpr
  intro x
  have hs : Summable (fun p => f p x) := summable_of_ne_finset_zero (s:=Y.signedWindow x (V+x))
    (fun p hp => by simp only [f,term_apply,if_neg hp])
  exact hs.hasSum

theorem one_point_endpoint (Y : Ordinates) (hg : Y.SignedCellGrowth) (F : SchwartzMap ℝ ℂ) :
    ∃ C : ℝ, 0≤C ∧ ∀ V : ℝ, 0≤V → ‖Y.centerMass F V-((Y.prefixSites V).card:ℂ)*(∫ x,F x)‖ ≤
      C*(1+Real.log (2+V)) := by
  obtain ⟨A,hA,hb⟩ := Y.window_difference hg
  let w := fun x : ℝ => (1+|x|)^2*‖F x‖
  have hw := weighted_integrable F
  refine ⟨A*(∫ x,w x),mul_nonneg hA (integral_nonneg fun x => by dsimp [w]; positivity),?_⟩
  intro V hV
  let n := (Y.prefixSites V).card
  let c := fun x => (Y.signedWindow x (V+x)).card
  let L := 1+Real.log (2+V)
  let E := fun x : ℝ => (((c x:ℂ)-n)*F x)
  have hE (x : ℝ) : ‖E x‖ ≤ (A*L)*w x := by
    have hn : ‖((c x:ℂ)-n)‖ = |(c x:ℝ)-n| := by
      change ‖(((c x:ℝ):ℂ)-((n:ℝ):ℂ))‖=_
      rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    dsimp only [E]
    rw [norm_mul,hn]
    calc _ ≤ A*(1+|x|)^2*L*‖F x‖ := mul_le_mul_of_nonneg_right (hb V hV x) (norm_nonneg _)
         _ = _ := by dsimp [w];ring
  have hmc : Measurable (fun x => (c x:ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (Y.measurable_window_card V)
  have hEi : Integrable E := (hw.const_mul (A*L)).mono' ((hmc.sub measurable_const).mul F.continuous.measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall hE)
  have hc : Integrable (fun x => (c x:ℂ)*F x) := by
    convert hEi.add (F.integrable.const_mul (n:ℂ)) using 1
    funext x
    change _ = ((c x:ℂ)-n)*F x+n*F x
    ring
  rw [Y.window_integral_identity V hV hg F,←integral_const_mul,←integral_sub hc (F.integrable.const_mul (n:ℂ))]
  calc
    _ = ‖∫ x,E x‖ := by congr 1;apply integral_congr_ae;filter_upwards with x;dsimp [E,c,n];ring
    _ ≤ ∫ x,‖E x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x,(A*L)*w x := integral_mono hEi.norm (hw.const_mul _) hE
    _ = _ := by rw [integral_const_mul];dsimp [L];ring

#print axioms window_integral_identity
#print axioms one_point_endpoint
end Work2.W10.Ordinates
