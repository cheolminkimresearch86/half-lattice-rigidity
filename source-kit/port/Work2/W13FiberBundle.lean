module

public import Work2.TensorLimit
public import Work2.AlternatingPlane
public import Work2.W8Taper
public import Work2.Dilate

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! Restrict a tensor of band-limited Schwartz functions along a surjective
identification of labels. Each coordinate of the restriction has exactly the
sum of its input bandwidths as a valid bound. -/
noncomputable section
open MeasureTheory SchwartzMap Finset Classical
open scoped FourierTransform RealInnerProductSpace
namespace Work2.Arithmetic
open Model

private theorem strict_diagonal {n : ℕ} (j : Fin n)
    (b : Fin n → ℝ) (g : Fin n → SchwartzMap ℝ ℂ)
    (hs : ∀ i, tsupport (𝓕 (g i : ℝ → ℂ)) ⊆ Set.Icc (-b i) (b i)) :
    ∃ f : SchwartzMap ℝ ℂ,
      tsupport (𝓕 (f : ℝ → ℂ)) ⊆ Set.Icc (-(∑ i,b i)) (∑ i,b i) ∧
      ∀ t, f t = ∏ i,g i t := by
  have hK (i : Fin n) := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hs i)
  obtain ⟨G,hG,hS⟩ := exists_bandlimited_tensor g hK
  have hk := (isCompact_univ_pi hK).of_isClosed_subset (isClosed_tsupport _) hS
  let D : ℝ →L[ℝ] Coordinates n :=
    ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ ℝ)
  have inj : Function.Injective D := by intro a b eq; exact congrFun eq j
  obtain ⟨K,_,anti⟩ := D.toLinearMap.injective_iff_antilipschitz.mp inj
  let f := compCLMOfAntilipschitz ℂ D.hasTemperateGrowth anti G
  refine ⟨f,?_,fun t => hG (D t)⟩
  let A := (coordEquiv n).symm.toContinuousLinearMap.comp D
  let T := compCLMOfContinuousLinearEquiv ℂ (coordEquiv n) G
  have hp : (fun x : ℝ => T (A x)) = f := by
    funext x
    change G (coordEquiv n ((coordEquiv n).symm (D x))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hAdj (ξ : EuclideanCoordinates n) : A.adjoint ξ = ∑ i,coordEquiv n ξ i := by
    apply ext_inner_left ℝ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp [PiLp.inner_apply, A, D, coordEquiv, Finset.sum_mul]
  have hKE : IsCompact (tsupport (𝓕 (T : EuclideanCoordinates n → ℂ))) := by
    change IsCompact (tsupport (𝓕 (fun t : EuclideanCoordinates n => G (coordEquiv n t))))
    rw [coordinate_support]
    exact (coordEquiv n).toHomeomorph.isCompact_preimage.mpr hk
  have h := fourier_pullback_support A T (hp ▸ f.integrable) hKE
  rw [hp] at h
  intro ξ hξ
  obtain ⟨η,hη,rfl⟩ := h hξ
  change η ∈ tsupport (𝓕 (fun t : EuclideanCoordinates n => G (coordEquiv n t))) at hη
  rw [coordinate_support] at hη
  have hh (i : Fin n) := hs i (hS hη i (Set.mem_univ _))
  rw [hAdj, Set.mem_Icc, ← Finset.sum_neg_distrib]
  exact ⟨sum_le_sum (fun i _ => (hh i).1), sum_le_sum (fun i _ => (hh i).2)⟩

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]

theorem strict_fiber_bundle (q : A → B) (hq : Function.Surjective q)
    (b : A → ℝ) (g : A → SchwartzMap ℝ ℂ) (hb : ∀ i, 0 ≤ b i) (ht : (∑ i,b i) < 2)
    (hs : ∀ i, tsupport (𝓕 (g i : ℝ → ℂ)) ⊆ Set.Icc (-b i) (b i)) :
    ∃ (d : B → ℝ) (f : B → SchwartzMap ℝ ℂ),
      (∀ i, 0 ≤ d i) ∧ (∑ i,d i) < 2 ∧
      (∀ i, tsupport (𝓕 (f i : ℝ → ℂ)) ⊆ Set.Icc (-d i) (d i)) ∧
      ∀ y : B → ℝ, (∏ i, f i (y i)) = ∏ i, g i (y (q i)) := by
  let d := fun c => ∑ i : {i // q i = c}, b i.val
  have summed : ∑ c, d c = ∑ i, b i := Fintype.sum_fiberwise q b
  have hf (c : B) : ∃ f : SchwartzMap ℝ ℂ,
      (tsupport (𝓕 (f : ℝ → ℂ)) ⊆ Set.Icc (-d c) (d c)) ∧
      ∀ t, f t = ∏ i : {i // q i = c}, g i.val t := by
    let e := (Fintype.equivFin {i // q i = c}).symm
    obtain ⟨i,hi⟩ := hq c
    obtain ⟨f,hf,hg⟩ := strict_diagonal (e.symm ⟨i,hi⟩) (fun j => b (e j).val)
      (fun j => g (e j).val) (fun j => hs (e j).val)
    have hd : (∑ j, b (e j).val) = d c := e.sum_comp (fun i => b i.val)
    rw [hd] at hf
    exact ⟨f,hf,fun t => (hg t).trans (e.prod_comp (fun i => g i.val t))⟩
  choose f hS he using hf
  refine ⟨d, f,fun _ => sum_nonneg (fun i _ => hb i.val), summed.trans_lt ht,hS,?_⟩
  intro y
  rw [← Fintype.prod_fiberwise q (fun i => g i (y (q i)))]
  apply prod_congr rfl
  intro c _
  rw [he]
  apply prod_congr rfl
  intro i _
  rw [i.property]

#print axioms strict_fiber_bundle

/-- Translating the frequency tensor gives the modulated taper with the
Fourier convention used by the signed occurrence tests. -/
private theorem taper_shift (ω a : ℝ) (ha : 0 < a) :
    ∃ g : SchwartzMap ℝ ℂ,
      tsupport (𝓕 (g : ℝ → ℂ)) ⊆ Set.Icc (-(|ω|+a)) (|ω|+a) ∧
      ∀ x, g x = modulation ω x * (Cutoffs.chi (a*x) : ℂ) := by
  let f := dilateSchwartz Cutoffs.chiTest a ha
  let H := compCLMOfAntilipschitz ℂ (temperate_add_right (-ω))
    (isometry_add_right (-ω)).antilipschitzWith (𝓕 f)
  let g := (FourierTransform.fourierCLE ℂ (SchwartzMap _ _)).symm H
  have hg : 𝓕 g = H := (FourierTransform.fourierCLE ℂ (SchwartzMap _ _)).apply_symm_apply H
  refine ⟨g,?_,?_⟩
  · have hb := dilateSchwartz_support Cutoffs.chiTest a ha Cutoffs.chiTest_band
    apply closure_minimal _ isClosed_Icc
    intro ξ hξ
    have hv : ξ+(-ω) ∈ tsupport (fourierTransformCLM ℝ f) := by
      apply subset_tsupport _
      intro h
      apply hξ
      rw [←SchwartzMap.fourier_coe, hg]
      exact h
    obtain ⟨hl,hu⟩ := hb hv
    rw [Set.mem_Icc]
    constructor <;> linarith [neg_le_abs ω,le_abs_self ω]
  · intro x
    have ht := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
      (innerₗ ℝ) (𝓕 (f : ℝ → ℂ)) (-ω)) (-x)
    change 𝓕 (H : ℝ → ℂ) (-x) = Real.fourierChar (innerₗ ℝ (-ω) (-x)) •
      𝓕 (𝓕 (f : ℝ → ℂ)) (-x) at ht
    change ((FourierTransform.fourierCLE ℂ (SchwartzMap _ _)).symm H) x = _
    rw [FourierTransform.fourierCLE_symm_apply, SchwartzMap.fourierInv_coe,
      Real.fourierInv_eq_fourier_neg,ht,← Real.fourierInv_eq_fourier_neg,
      f.continuous.fourierInv_fourier_eq f.integrable (fourierTransformCLM ℝ f).integrable,
      Circle.smul_def,Real.fourierChar_apply,smul_eq_mul]
    simp [modulation,f,Cutoffs.chiTest_apply,RCLike.inner_apply]
    left
    congr 1
    ring

theorem tensorProbe_bundle {n : ℕ} (F : SchwartzMap (Model.Coordinates n) ℂ)
    (hF : TensorProbe F) :
    ∃ (b : Fin n → ℝ) (g : Fin n → SchwartzMap ℝ ℂ),
      (∀ i, 0 ≤ b i) ∧ (∑ i,b i) < 2 ∧
      (∀ i, tsupport (𝓕 (g i : ℝ → ℂ)) ⊆ Set.Icc (-b i) (b i)) ∧
      ∀ y : Model.Coordinates n, F y = ∏ i, g i (y i) := by
  obtain ⟨_,ω,a,ha,ht,hg⟩ := hF
  choose g hS he using fun i => taper_shift (ω i) a ha
  refine ⟨fun i => |ω i|+a,g,fun i => add_nonneg (abs_nonneg _) ha.le,ht,hS,?_⟩
  intro y
  simp_rw [hg,he]

#print axioms tensorProbe_bundle
end Work2.Arithmetic
