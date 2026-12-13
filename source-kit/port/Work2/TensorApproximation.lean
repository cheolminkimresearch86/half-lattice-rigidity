module

public import Work2.GridPartition
public import Work2.FourierTrace
public import Work2.W8Taper
public import Work2.BandSynthesis

@[expose] public section

/-! Actual Fourier transform, rational box quadrature and compact test cutoff.
The retained indices are selected by their centers and the given support margin. -/
noncomputable section
open Set MeasureTheory SchwartzMap
open scoped FourierTransform BigOperators
namespace Work2.Arithmetic
open Model

theorem fourier_integrable {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) : Integrable (fourier F) := by
  let S := compCLMOfContinuousLinearEquiv ℂ (coordEquiv n) F
  apply ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)).mp
  have eq : (fun ξ : EuclideanCoordinates n => fourier F (coordEquiv n ξ)) = 𝓕 (S : EuclideanCoordinates n → ℂ) :=
    funext (fun ξ => (coordinates_fourier F ξ).symm)
  change Integrable (fun ξ : EuclideanCoordinates n => fourier F (coordEquiv n ξ))
  rw [eq]; exact (fourierTransformCLM ℝ S).integrable

theorem fourier_recovery {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) (x : Coordinates n) :
    (∫ ξ, fourier F ξ * phase x ξ) = F x := by
  let S := compCLMOfContinuousLinearEquiv ℂ (coordEquiv n) F
  let u := (coordEquiv n).symm x
  have h := congrFun (S.continuous.fourierInv_fourier_eq S.integrable (fourierTransformCLM ℝ S).integrable) u
  rw [Real.fourierInv_eq_fourier_neg] at h
  have he : (𝓕 (S : EuclideanCoordinates n → ℂ) : EuclideanCoordinates n → ℂ) = fun ξ => fourier F (coordEquiv n ξ) := funext (coordinates_fourier F)
  rw [he, coordinates_fourier] at h
  convert h using 1
  · unfold Model.fourier phase
    apply integral_congr_ae
    filter_upwards with ξ
    congr 1
    have hneg : coordEquiv n (-u) = -x := by rw [map_neg, ContinuousLinearEquiv.apply_symm_apply]
    rw [hneg]; simp only [Pi.neg_apply,mul_neg, Finset.sum_neg_distrib,neg_mul,mul_neg,neg_neg]
    congr 3
    simp only [mul_comm]
  · rfl

def retained {n : ℕ} (K : ℕ) (σ : ℝ) := (gridKeys n K).filter fun j =>
  bandwidth (center K j) ≤ 2 - σ + n/(2*(K:ℝ))

theorem retained_cover {n K : ℕ} (hK : 0 < K) {σ : ℝ} (hσ : 0 ≤ σ)
    {ξ : Coordinates n} (hξ : bandwidth ξ ≤ 2-σ) :
    boxIndex K ξ ∈ retained (n:=n) K σ := by
  apply Finset.mem_filter.mpr
  refine ⟨covers_support ξ (by linarith),?_⟩
  have hd := center_error hK (boxIndex K ξ) (ξ:=ξ) rfl
  have htriangle (ω : Coordinates n) : bandwidth ω ≤ bandwidth (ω-ξ) + bandwidth ξ := by
    unfold bandwidth; rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => by simpa only [Pi.sub_apply, sub_add_cancel] using abs_add_le (ω i-ξ i) (ξ i))
  linarith [htriangle (center K (boxIndex K ξ))]

def quadrature {n : ℕ} (K : ℕ) (σ : ℝ) (F : SchwartzMap (Coordinates n) ℂ) (x : Coordinates n) :=
  ∑ j : ↥(retained (n:=n) K σ), (∫ ξ in gridBox K j.val, fourier F ξ) * phase x (center K j.val)

/-- Uniform pointwise error for the actual tensor coefficients in the manuscript. -/
theorem quadrature_error {n K : ℕ} (hK : 0 < K) {σ : ℝ} (hσ : 0 ≤ σ)
    (F : SchwartzMap (Coordinates n) ℂ)
    (hF : ∀ ξ ∈ Function.support (fourier F), bandwidth ξ ≤ 2-σ) (x : Coordinates n) :
    ‖quadrature K σ F x - F x‖ ≤ (2*Real.pi*‖x‖*(n/(2*(K:ℝ)))) * ∫ ξ, ‖fourier F ξ‖ := by
  let T := ↥(retained (n:=n) K σ)
  let B (j : T) := gridBox K j.val
  have he : ∀ ξ, ξ ∉ ⋃ j, B j → fourier F ξ = 0 := by
    intro ξ hh
    by_contra hn
    have hret := retained_cover hK hσ (hF ξ hn)
    exact hh (mem_iUnion.mpr ⟨⟨boxIndex K ξ, hret⟩,rfl⟩)
  have hdis : Pairwise (Function.onFun Disjoint B) := fun _ _ h => boxes_disjoint K (Subtype.val_injective.ne h)
  have hb := partition_error (fourier_integrable F) B (fun j => box_measurable K j.val) hdis
    (fun j => center K j.val) x (fun j ξ hξ => center_error hK j.val hξ)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun ξ hξ => by rw [he ξ hξ,zero_mul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun ξ hξ => by rw [he ξ hξ,norm_zero]),
    fourier_recovery] at hb
  exact hb

def taper {n : ℕ} (a : ℝ) (x : Coordinates n) : ℝ := ∏ i, Cutoffs.chi (a*x i)
theorem taper_range {n : ℕ} (a : ℝ) (x : Coordinates n) : taper a x ∈ Icc (0:ℝ) 1 :=
  ⟨Finset.prod_nonneg (fun _ _ => Cutoffs.chi_nonneg _), Finset.prod_le_one₀ (fun _ _ => Cutoffs.chi_nonneg _) (fun _ _ => Cutoffs.chi_le_one _)⟩

theorem taper_error {n : ℕ} (a : ℝ) (x : Coordinates n) :
    |1-taper a x| ≤ 2*Real.pi*|a| * ∑ i, |x i| := by
  have hu (s : Finset (Fin n)) : 1-(∏ i ∈ s,Cutoffs.chi (a*x i)) ≤
      2*Real.pi*|a| * ∑ i ∈ s, |x i| := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,mul_add]
      have hh := Cutoffs.chi_error (a*x i)
      rw [abs_mul] at hh
      have hle := Finset.prod_le_one₀ (s:=s) (fun j _ => Cutoffs.chi_nonneg (a*x j)) (fun j _ => Cutoffs.chi_le_one _)
      nlinarith [le_abs_self (1-Cutoffs.chi (a*x i)),mul_nonneg (sub_nonneg.mpr (Cutoffs.chi_le_one (a*x i))) (sub_nonneg.mpr hle)]
  rw [abs_of_nonneg (sub_nonneg.mpr (taper_range a x).2)]
  exact hu _

end Work2.Arithmetic
