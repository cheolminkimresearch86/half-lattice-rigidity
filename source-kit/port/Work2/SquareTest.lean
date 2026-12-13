module

public import Work2.FourierTrace
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! Construction of the joint two- and four-variable tests for Lemma 2.
A tensor product of bandlimited one-dimensional Schwartz functions is
realized by taking the inverse Fourier transform of its compactly supported
frequency tensor, avoiding derivative-by-derivative product estimates. -/

noncomputable section
open MeasureTheory Set SchwartzMap
open scoped FourierTransform Real Topology ContDiff

namespace Work2

theorem fourier_coordinate_tensor {n : ℕ} (f : Fin n → ℝ → ℂ) (ξ : Model.Coordinates n) :
    Model.fourier (fun x => ∏ i, f i (x i)) ξ = ∏ i, 𝓕 (f i) (ξ i) := by
  let wave (x u : ℝ) := Complex.exp (((-2*Real.pi*x*u : ℝ) : ℂ)*Complex.I)
  have hexp (x : Model.Coordinates n) :
      Complex.exp (((-2 * Real.pi * ∑ i, x i*ξ i : ℝ):ℂ) * Complex.I) =
        ∏ i, wave (x i) (ξ i) := by
    unfold wave
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold Model.fourier
  simp_rw [hexp, ← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_prod (E := fun _ : Fin n => ℝ) (fun i (t : ℝ) => f i t * wave t (ξ i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [Real.fourier_real_eq_integral_exp_smul]
  congr 1
  funext t
  simp [wave, mul_comm, smul_eq_mul]

private theorem tensor_support {n : ℕ} (f : Fin n → ℝ → ℂ)
    (hK : ∀ i, IsCompact (tsupport (f i))) :
    tsupport (fun x : Model.Coordinates n => ∏ i, f i (x i)) ⊆
      Set.pi univ (fun i => tsupport (f i)) := by
  apply closure_minimal _ (isCompact_univ_pi hK).isClosed
  intro x hx i _
  apply subset_tsupport
  by_contra hz
  apply hx
  change ∏ j, f j (x j) = 0
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simpa using hz

/-- A genuine Schwartz tensor with the prescribed physical values and
frequency support. -/
theorem exists_bandlimited_tensor {n : ℕ} (f : Fin n → SchwartzMap ℝ ℂ)
    (hK : ∀ i, IsCompact (tsupport (𝓕 (f i : ℝ → ℂ)))) :
    ∃ G : SchwartzMap (Model.Coordinates n) ℂ,
      (∀ x, G x = ∏ i, f i (x i)) ∧
      tsupport (Model.fourier G) ⊆ Set.pi univ (fun i => tsupport (𝓕 (f i : ℝ → ℂ))) := by
  let coeff := fun (ξ : Model.Coordinates n) => ∏ i, 𝓕 (f i : ℝ → ℂ) (ξ i)
  have hs : ContDiff ℝ ∞ coeff :=
    contDiff_prod fun i _ => ((fourierTransformCLM ℝ (f i)).smooth').comp (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)
  have hc : HasCompactSupport coeff := (isCompact_univ_pi hK).of_isClosed_subset
    isClosed_closure (tensor_support _ hK)
  let H := schwartzOfCompactSmooth coeff hs hc
  let HE := compCLMOfContinuousLinearEquiv ℂ (coordEquiv n) H
  let GE := (FourierTransform.fourierCLE ℂ (SchwartzMap _ _)).symm HE
  let G := compCLMOfContinuousLinearEquiv ℂ (coordEquiv n).symm GE
  have hG (x : Model.Coordinates n) : G x = ∏ i, f i (x i) := by
    change ((FourierTransform.fourierCLE ℂ (SchwartzMap _ _)).symm HE) ((coordEquiv n).symm x) = _
    rw [FourierTransform.fourierCLE_symm_apply, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
    change 𝓕 (fun t => coeff (coordEquiv n t)) (-((coordEquiv n).symm x)) = _
    rw [coordinates_fourier, show coordEquiv n (-((coordEquiv n).symm x)) = -x by rw [map_neg, ContinuousLinearEquiv.apply_symm_apply]]
    rw [show Model.fourier coeff (-x) = ∏ i, 𝓕 (𝓕 (f i : ℝ → ℂ)) (-x i) from fourier_coordinate_tensor _ _]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Real.fourierInv_eq_fourier_neg]
    exact congrFun ((f i).continuous.fourierInv_fourier_eq (f i).integrable (fourierTransformCLM ℝ (f i)).integrable) _
  refine ⟨G,hG,?_⟩
  have hit : Model.fourier G = coeff := by
    funext ξ
    simp_rw [show (G : Model.Coordinates n → ℂ) = _ from funext hG]
    exact fourier_coordinate_tensor _ _
  rw [hit]
  exact tensor_support _ hK

#print axioms Work2.fourier_coordinate_tensor
#print axioms Work2.exists_bandlimited_tensor

/-- Pullback-support statement on product coordinates, using the explicit transpose. -/
theorem coordinate_pullback_support {n m : ℕ} (A : Model.Coordinates m →L[ℝ] Model.Coordinates n)
    (B : Model.Coordinates n → Model.Coordinates m)
    (hB : ∀ x ξ, ∑ i, A x i * ξ i = ∑ j, x j * B ξ j)
    (F : SchwartzMap (Model.Coordinates n) ℂ) (hg : Integrable (fun x => F (A x)))
    (hk : IsCompact (tsupport (Model.fourier F))) :
    tsupport (Model.fourier (fun x => F (A x))) ⊆ B '' tsupport (Model.fourier F) := by
  let AE := (coordEquiv n).symm.toContinuousLinearMap.comp (A.comp (coordEquiv m).toContinuousLinearMap)
  let FE := compCLMOfContinuousLinearEquiv ℂ (coordEquiv n) F
  have hadj (ξ : EuclideanCoordinates n) : AE.adjoint ξ = (coordEquiv m).symm (B (coordEquiv n ξ)) := by
    apply ext_inner_left ℝ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right]
    simpa [PiLp.inner_apply, AE, coordEquiv, mul_comm] using hB (coordEquiv m x) (coordEquiv n ξ)
  have hcomp : IsCompact (tsupport (𝓕 (FE : EuclideanCoordinates n → ℂ))) := by
    change IsCompact (tsupport (𝓕 (fun x : EuclideanCoordinates n => F (coordEquiv n x))))
    rw [coordinate_support]
    exact (coordEquiv n).toHomeomorph.isCompact_preimage.mpr hk
  have hIg : Integrable (fun x : EuclideanCoordinates m => FE (AE x)) :=
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).integrable_comp_emb
      ((MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm).measurableEmbedding).mpr hg
  have hs := fourier_pullback_support AE FE hIg hcomp
  change tsupport (𝓕 (fun x : EuclideanCoordinates m => F (A (coordEquiv m x)))) ⊆
    AE.adjoint '' tsupport (𝓕 (fun x : EuclideanCoordinates n => F (coordEquiv n x))) at hs
  rw [coordinate_support (fun x => F (A x)), coordinate_support] at hs
  intro η hη
  have he : (coordEquiv m).symm η ∈ (coordEquiv m) ⁻¹' tsupport (Model.fourier (fun x => F (A x))) := hη
  obtain ⟨ξ,hξ,hx⟩ := hs he
  refine ⟨coordEquiv n ξ,hξ,?_⟩
  rw [hadj] at hx
  exact (coordEquiv m).symm.injective hx

def edgePairCoords (L : ℝ) (hL : L ≠ 0) : Model.Coordinates 4 ≃L[ℝ] Model.Coordinates 4 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => ![x 0 / L, x 1 - x 0, x 2 / L, x 3 - x 2]
      invFun := fun y => ![L*y 0, y 1+L*y 0, L*y 2, y 3+L*y 2]
      left_inv := by intro x; funext i; fin_cases i <;> simp <;> field_simp <;> ring
      right_inv := by intro y; funext i; fin_cases i <;> simp [hL]
      map_add' := by intro x y; funext i; fin_cases i <;> simp <;> ring
      map_smul' := by intro t x; funext i; fin_cases i <;> simp <;> ring }

private def edgePairFreq (L : ℝ) (ξ : Model.Coordinates 4) : Model.Coordinates 4 :=
  ![ξ 0/L - ξ 1, ξ 1, ξ 2/L - ξ 3, ξ 3]

/-- The unnormalized four-variable joint test in the square of the ordered
pair statistic is Schwartz and strict whenever 4b+2B/L<2. -/
theorem strict_square_test (w f : SchwartzMap ℝ ℂ) (L b B : ℝ) (hL : 0 < L)
    (hw : tsupport (𝓕 (w : ℝ → ℂ)) ⊆ Icc (-B) B) (hf : tsupport (𝓕 (f : ℝ → ℂ)) ⊆ Icc (-b) b)
    (hm : 4*b + 2*B/L < 2) :
    ∃ Q : SchwartzMap (Model.Coordinates 4) ℂ, Model.StrictTest Q ∧
      ∀ x, Q x = w (x 0/L) * f (x 1-x 0) * w (x 2/L) * f (x 3-x 2) := by
  let K : Fin 4 → SchwartzMap ℝ ℂ := ![w,f,w,f]
  have hwc := isCompact_Icc.of_isClosed_subset isClosed_closure hw
  have hfc := isCompact_Icc.of_isClosed_subset isClosed_closure hf
  have hkc : ∀ i, IsCompact (tsupport (𝓕 (K i : ℝ → ℂ))) := by
    intro i; fin_cases i <;> first | exact hwc | exact hfc
  obtain ⟨G,hG,hs⟩ := exists_bandlimited_tensor K hkc
  let A := edgePairCoords L hL.ne'
  let Q := compCLMOfContinuousLinearEquiv ℂ A G
  have hp (x ξ : Model.Coordinates 4) : ∑ i, A x i * ξ i = ∑ j, x j * edgePairFreq L ξ j := by
    simp [A, edgePairCoords, edgePairFreq, Fin.sum_univ_succ]; ring
  have hgc := (isCompact_univ_pi hkc).of_isClosed_subset isClosed_closure hs
  have sub := coordinate_pullback_support A.toContinuousLinearMap _ hp G Q.integrable hgc
  have hc : Continuous (edgePairFreq L) := by
    apply continuous_pi; intro i; fin_cases i <;> simp [edgePairFreq] <;> fun_prop
  refine ⟨Q, ⟨(hgc.image hc).of_isClosed_subset isClosed_closure sub, ?_⟩, ?_⟩
  · intro η hη
    obtain ⟨ξ,hξ,rfl⟩ := sub hη
    have hb₀ : |ξ 0| ≤ B := abs_le.mpr (hw (hs hξ 0 trivial))
    have hb₁ : |ξ 1| ≤ b := abs_le.mpr (hf (hs hξ 1 trivial))
    have hb₂ : |ξ 2| ≤ B := abs_le.mpr (hw (hs hξ 2 trivial))
    have hb₃ : |ξ 3| ≤ b := abs_le.mpr (hf (hs hξ 3 trivial))
    have h₀ := (abs_sub (ξ 0/L) (ξ 1)).trans (add_le_add
      (by simpa [abs_div, abs_of_pos hL] using div_le_div_of_nonneg_right hb₀ hL.le) hb₁)
    have h₂ := (abs_sub (ξ 2/L) (ξ 3)).trans (add_le_add
      (by simpa [abs_div, abs_of_pos hL] using div_le_div_of_nonneg_right hb₂ hL.le) hb₃)
    change ∑ j, |edgePairFreq L ξ j| < 2
    simp [edgePairFreq, Fin.sum_univ_succ]
    linarith [show 2*B/L = 2*(B/L) by ring]
  · intro x
    change G (A x) = _
    rw [hG]
    simp [K,A,edgePairCoords,Fin.prod_univ_succ]
    ring

#print axioms Work2.coordinate_pullback_support
#print axioms Work2.strict_square_test

end Work2
