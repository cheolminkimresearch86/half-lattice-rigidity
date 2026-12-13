module

public import Work2.W13SineTraceSlice
public import Work2.Marginal
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! Exact Fourier pushforward on total-frequency-zero hyperplanes for
occurrence diagonals. The weights can be merely continuous, in particular
the piecewise-linear maxima and minima of the connected sine trace. -/

noncomputable section
open MeasureTheory Finset SchwartzMap Set
open scoped ContDiff FourierTransform
namespace Work2.Arithmetic
open Model
variable {n m : ℕ}

def sinePush (b : Fin n → Fin m) (w : Coordinates n) (j : Fin m) : ℝ :=
  ∑ i, if b i = j then w i else 0

@[fun_prop] theorem continuous_sinePush (b : Fin n → Fin m) : Continuous (sinePush b) := by
  apply continuous_pi
  intro j
  unfold sinePush
  apply continuous_finsetSum
  intro i _
  split <;> fun_prop

theorem sinePush_sum (b : Fin n → Fin m) (w : Coordinates n) :
    ∑ j, sinePush b w j = ∑ i, w i := by
  simpa only [sinePush, one_mul] using labelDiagonal_pairing b (fun _ => 1) w

theorem continuous_sineFourier (F : SchwartzMap (Coordinates n) ℂ) :
    Continuous (Model.fourier F) := by
  simpa only [show (chartFourier F : Coordinates n → ℂ) = Model.fourier F from
    funext (chartFourier_apply F)] using (chartFourier F).continuous

theorem sine_diagonal_smooth_pairing (b : Fin n → Fin m) (onto : Function.Surjective b)
    (F : SchwartzMap (Coordinates n) ℂ) (φ : SchwartzMap (Coordinates m) ℂ) :
    (∫ η, Model.fourier (restrictLabels b onto F) η * φ η) =
      ∫ ξ, Model.fourier F ξ * φ (sinePush b ξ) := by
  let G := restrictLabels b onto F
  let S := compCLMOfContinuousLinearEquiv ℂ (coordEquiv n) F
  let Φ := compCLMOfContinuousLinearEquiv ℂ (coordEquiv m) φ
  let A := (coordEquiv n).symm.toContinuousLinearMap.comp
    ((labelDiagonal b).comp (coordEquiv m).toContinuousLinearMap)
  have hadj (ξ : EuclideanCoordinates n) :
      A.adjoint ξ = (coordEquiv m).symm (sinePush b (coordEquiv n ξ)) := by
    apply ext_inner_left ℝ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right]
    simpa [PiLp.inner_apply, A, coordEquiv, labelDiagonal, sinePush, mul_comm] using
      (labelDiagonal_pairing b (fun j => x j) (fun i => ξ i)).symm
  have hg : Integrable (fun x : EuclideanCoordinates m => S (A x)) :=
    (compCLMOfContinuousLinearEquiv ℂ (coordEquiv m) G).integrable
  have h := fourier_pullback_pairing A S hg Φ
  change (∫ η, 𝓕 (fun x => G (coordEquiv m x)) η * φ (coordEquiv m η)) =
    ∫ ξ, 𝓕 (fun x => F (coordEquiv n x)) ξ * φ (coordEquiv m (A.adjoint ξ)) at h
  simp only [coordinates_fourier, hadj, ContinuousLinearEquiv.apply_symm_apply] at h
  rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).integral_comp'
      (fun η => Model.fourier (restrictLabels b onto F) η * φ η),
    ← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp'
      (fun ξ => Model.fourier F ξ * φ (sinePush b ξ))]
  exact h

private theorem sine_pairing_bound {H : Coordinates n → ℂ} (hc : Continuous H)
    (hk : HasCompactSupport H) {P : Coordinates n → Coordinates m} (hp : Continuous P)
    {φ ψ : Coordinates m → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    {δ : ℝ} (hd : ∀ x ∈ tsupport H, dist (ψ (P x)) (φ (P x)) ≤ δ) :
    dist (∫ x, H x * ψ (P x)) (∫ x, H x * φ (P x)) ≤ (∫ x, ‖H x‖) * δ := by
  have h₁ : Integrable (fun x => H x * ψ (P x)) :=
    (hc.mul (hψ.comp hp)).integrable_of_hasCompactSupport hk.mul_right
  have h₂ : Integrable (fun x => H x * φ (P x)) :=
    (hc.mul (hφ.comp hp)).integrable_of_hasCompactSupport hk.mul_right
  rw [dist_eq_norm, ← integral_sub h₁ h₂, ← integral_mul_const]
  apply norm_integral_le_of_norm_le ((hc.integrable_of_hasCompactSupport hk).norm.mul_const δ)
  filter_upwards with x
  by_cases hx : x ∈ tsupport H
  · rw [← mul_sub, norm_mul, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hd _ hx) (norm_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- Integrate a continuous function of block frequencies. Approximation
is uniform only on the two compact Fourier supports actually used. -/
theorem sine_diagonal_continuous_pairing (b : Fin n → Fin m) (onto : Function.Surjective b)
    (F : SchwartzMap (Coordinates n) ℂ) (hF : StrictTest F)
    (φ : Coordinates m → ℂ) (hφ : Continuous φ) :
    (∫ η, Model.fourier (restrictLabels b onto F) η * φ η) =
      ∫ ξ, Model.fourier F ξ * φ (sinePush b ξ) := by
  let H := Model.fourier (restrictLabels b onto F)
  let J := Model.fourier F
  have hk : HasCompactSupport H := (strictTest_restrictLabels b onto F hF).1
  have hl : HasCompactSupport J := hF.1
  have hc : Continuous H := continuous_sineFourier _
  have hd : Continuous J := continuous_sineFourier _
  let K := tsupport H ∪ sinePush b '' tsupport J
  have hK : IsCompact K := hk.union (hl.image (continuous_sinePush b))
  obtain ⟨a, ha, _, hka, _⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty
    (disjoint_empty _)
  let φ₀ := fun x => a x • φ x
  have hc₀ : Continuous φ₀ := a.continuous.smul hφ
  have hk₀ : HasCompactSupport φ₀ := hka.smul_right
  apply eq_of_forall_dist_le
  intro ε hε
  let M := (∫ x, ‖H x‖) + (∫ x, ‖J x‖)
  have hM : 0 ≤ M := add_nonneg (integral_nonneg (fun _ => norm_nonneg _))
    (integral_nonneg (fun _ => norm_nonneg _))
  let δ := ε / (M+1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨g, hg, hdist, hs⟩ := hc₀.exists_contDiff_approx ⊤
    (ε := fun _ => δ) continuous_const (fun _ => hδ)
  let ψ := schwartzOfCompactSmooth g hg (hk₀.mono hs)
  have hdist' (y) (hy : y ∈ K) : dist (ψ y) (φ y) ≤ δ := by
    have hu : a y = 1 := ha hy
    change dist (g y) (φ y) ≤ δ
    simpa only [φ₀, hu, one_smul] using (hdist y).le
  have h₁ := sine_pairing_bound hc hk (P := id) continuous_id hφ ψ.continuous
    (δ := δ) (fun y hy => hdist' _ (Or.inl hy))
  have h₂ := sine_pairing_bound hd hl (continuous_sinePush b) hφ ψ.continuous
    (δ := δ) (fun y hy => hdist' _ (Or.inr ⟨y,hy,rfl⟩))
  rw [dist_comm] at h₁
  have he := sine_diagonal_smooth_pairing b onto F ψ
  change (∫ y, H y * ψ (id y)) = (∫ x, J x * ψ (sinePush b x)) at he
  rw [he] at h₁
  refine (dist_triangle _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← add_mul]
  change M * δ ≤ ε
  exact (mul_le_mul_of_nonneg_right (by linarith : M ≤ M+1) hδ.le).trans_eq
    (mul_div_cancel₀ _ (by linarith : M+1 ≠ 0))

/-- Pulling a test back to a diagonal is exactly block summation on the
zero-sum Fourier slice, including the correct unnormalized hyperplane measure. -/
theorem sine_diagonal_slice (b : Fin (n+1) → Fin (m+1)) (onto : Function.Surjective b)
    (F : SchwartzMap (Coordinates (n+1)) ℂ) (hF : StrictTest F)
    (φ : Coordinates (m+1) → ℂ) (hφ : Continuous φ) :
    (∫ v, Model.fourier (restrictLabels b onto F) (sineClosed v) * φ (sineClosed v)) =
      ∫ u, Model.fourier F (sineClosed u) * φ (sinePush b (sineClosed u)) := by
  let H := fun η => Model.fourier (restrictLabels b onto F) η * φ η
  let J := fun ξ => Model.fourier F ξ * φ (sinePush b ξ)
  have hk : HasCompactSupport (Model.fourier (restrictLabels b onto F)) :=
    (strictTest_restrictLabels b onto F hF).1
  have hl : HasCompactSupport (Model.fourier F) := hF.1
  apply sineSlice_at_zero (H := H) (J := J) ((continuous_sineFourier _).mul hφ) hk.mul_right
    ((continuous_sineFourier F).mul (hφ.comp (continuous_sinePush b))) hl.mul_right
  intro g hg
  have h := sine_diagonal_continuous_pairing b onto F hF (fun y => g (∑ i, y i) • φ y)
    ((hg.comp (by fun_prop : Continuous (fun y : Coordinates (m+1) => ∑ i, y i))).smul hφ)
  simpa only [H, J, sinePush_sum, mul_smul_comm] using h

#print axioms sine_diagonal_smooth_pairing
#print axioms sine_diagonal_continuous_pairing
#print axioms sine_diagonal_slice
end Work2.Arithmetic
