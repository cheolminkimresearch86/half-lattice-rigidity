module

public import Work2.Marginal
public import Work2.SquareTest
public import Work2.StrictRegion

@[expose] public section

/-! Cancellation of one free alternating lattice index after integration over
the common translation, for every strictly admissible multivariate test.
No coordinate support bound on the original absolute-coordinate test is assumed. -/
noncomputable section
open Set MeasureTheory SchwartzMap
open scoped FourierTransform RealInnerProductSpace
namespace Work2.Model

theorem temperate_add_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : E) :
    Function.HasTemperateGrowth (fun x : E => x+z) := by
  apply Function.HasTemperateGrowth.of_fderiv (k:=1) (C:=1+‖z‖)
    (hf := differentiable_id.add_const z)
  · have he : fderiv ℝ (fun x : E => x+z) = fun _ => ContinuousLinearMap.id ℝ E := by
      funext x
      simpa using (fderiv_add_const (𝕜:=ℝ) (f:=id) (x:=x) z)
    change Function.HasTemperateGrowth (fderiv ℝ fun x : E => x+z)
    rw [he]
    exact .const _
  · intro x
    change ‖x+z‖ ≤ _
    rw [pow_one]
    nlinarith [norm_add_le x z, mul_nonneg (norm_nonneg x) (norm_nonneg z)]

def translated {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) (z : Coordinates n) :
    SchwartzMap (Coordinates n) ℂ :=
  compCLMOfAntilipschitz ℂ (temperate_add_right z) (isometry_add_right z).antilipschitz F

@[simp] theorem translated_apply {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) (z x : Coordinates n) :
    translated F z x = F (x+z) := rfl

theorem translated_support {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ)
    (z : Coordinates n) : tsupport (fourier (translated F z)) ⊆ tsupport (fourier F) := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro η hη
    apply subset_tsupport _
    intro h
    apply hη
    let FE := fun x : EuclideanCoordinates n => F (coordEquiv n x)
    let q := (coordEquiv n).symm z
    let u := (coordEquiv n).symm η
    have ht := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
      (innerₗ (EuclideanCoordinates n)) FE q) u
    have h0 : 𝓕 FE u = 0 := by
      change 𝓕 (fun x : EuclideanCoordinates n => F (coordEquiv n x)) ((coordEquiv n).symm η) = 0
      rwa [coordinates_fourier, ContinuousLinearEquiv.apply_symm_apply]
    change 𝓕 (FE ∘ (fun x => x+q)) u = _ at ht
    change 𝓕 FE u = 0 at h0
    rw [show VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ (EuclideanCoordinates n)) FE u = 0 from h0, smul_zero] at ht
    have hx : (FE ∘ (fun x => x+q)) =
        fun x : EuclideanCoordinates n => translated F z (coordEquiv n x) := by
      funext x
      change F (coordEquiv n (x+q)) = F ((coordEquiv n x)+z)
      simp only [q, map_add, ContinuousLinearEquiv.apply_symm_apply]
    rwa [hx, coordinates_fourier, ContinuousLinearEquiv.apply_symm_apply] at ht
theorem strict_translated {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ)
    (hf : StrictTest F) (z : Coordinates n) : StrictTest (translated F z) := by
  have sub := translated_support F z
  exact ⟨hf.1.of_isClosed_subset (isClosed_tsupport _) sub,fun _ hξ => hf.2 (sub hξ)⟩

def gapPlane {n : ℕ} (i : Fin n) : Coordinates 2 →L[ℝ] Coordinates n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x j => x 1 + if j=i then x 0 else 0
    map_add' := by intro x y; ext j; by_cases h : j=i <;> simp [h] <;> ring
    map_smul' := by intro t x; ext j; by_cases h : j=i <;> simp [h] <;> ring }

private theorem gapPlane_injective {n : ℕ} (i j : Fin n) (hji : j ≠ i) :
    Function.Injective (gapPlane i) := by
  intro x y eq
  have he : x 1 = y 1 := by simpa [gapPlane,hji] using congrFun eq j
  have he' : x 1+x 0=y 1+y 0 := by simpa [gapPlane] using congrFun eq i
  ext k
  fin_cases k
  · change x 0 = y 0
    linarith
  · exact he

private theorem gapPlane_pairing {n : ℕ} (i : Fin n) (x : Coordinates 2) (ξ : Coordinates n) :
    ∑ j, gapPlane i x j * ξ j = ∑ l, x l * (![ξ i,∑ j, ξ j]:Coordinates 2) l := by
  simp [gapPlane,Fin.sum_univ_two,add_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,ite_mul]
  ring

private theorem zero_total_frequency_bound {n : ℕ} (i : Fin n) (ξ : Coordinates n)
    (hs : ∑ j, ξ j=0) : 2*|ξ i| ≤ bandwidth ξ := by
  have h := Finset.sum_erase_add (s:=Finset.univ) (f:=ξ) (Finset.mem_univ i)
  have he : ∑ j ∈ Finset.univ.erase i, ξ j = -ξ i := by linarith
  have hab := Finset.abs_sum_le_sum_abs ξ (Finset.univ.erase i)
  rw [he,abs_neg] at hab
  have hv := Finset.sum_erase_add (s:=Finset.univ) (f:=fun j => |ξ j|) (Finset.mem_univ i)
  unfold bandwidth
  linarith

/-- The actual function of a free displacement after averaging the common anchor
is Schwartz with each such one-dimensional Fourier band strictly inside (-1,1). -/
theorem exists_averaged_gap_slice {n : ℕ} (i j : Fin n) (hji : j ≠ i)
    (F : SchwartzMap (Coordinates n) ℂ) (hF : StrictTest F) (z : Coordinates n) :
    ∃ h : SchwartzMap ℝ ℂ,
      (∀ u, h u = ∫ a : ℝ, F (fun k => (a + if k=i then u else 0) + z k)) ∧
      tsupport (fourierTransformCLM ℝ h) ⊆ Ioo (-1) 1 := by
  let T := translated F z
  let A := gapPlane i
  obtain ⟨K,hK,hA⟩ := A.toLinearMap.injective_iff_antilipschitz.mp (gapPlane_injective i j hji)
  let G := compCLMOfAntilipschitz ℂ A.hasTemperateGrowth hA T
  obtain ⟨h,hval,hat⟩ := exists_planarMarginal G
  refine ⟨h,hval,?_⟩
  have ht := strict_translated F hF z
  have hs := coordinate_pullback_support A (fun ξ => ![ξ i,∑ k, ξ k]) (gapPlane_pairing i) T G.integrable ht.1
  let e := fun t : ℝ => (![t,0]:Coordinates 2)
  have hc : Continuous e := by apply continuous_pi; intro l; fin_cases l <;> first | exact continuous_id | exact continuous_const
  have hm : tsupport (fourierTransformCLM ℝ h) ⊆ e ⁻¹' tsupport (fourier G) := by
    apply closure_minimal _ ((isClosed_tsupport _).preimage hc)
    intro u hu
    change e u ∈ tsupport (fourier G)
    apply subset_tsupport _
    change fourier G ![u,0] ≠ 0
    rw [← hat]
    exact hu
  intro u hu
  obtain ⟨ξ,hξ,he⟩ := hs (hm hu)
  have h1 : ξ i = u := congrFun he 0
  have h0 : ∑ k, ξ k=0 := congrFun he 1
  have hb := zero_total_frequency_bound i ξ h0
  have hl := ht.2 hξ
  have hlt : |u|<1 := by rw [← h1]; change bandwidth ξ < 2 at hl; linarith
  exact abs_lt.mp hlt

theorem alternating_averaged_gap_zero {n : ℕ} (i j : Fin n) (hji : j ≠ i)
    (F : SchwartzMap (Coordinates n) ℂ) (hF : StrictTest F) (z : Coordinates n) :
    (∑' m : ℤ, (∫ a : ℝ, F (fun k => (a + if k=i then (m:ℝ)/2 else 0) + z k)) *
      (-1:ℂ)^m) = 0 := by
  obtain ⟨h,hv,hf⟩ := exists_averaged_gap_slice i j hji F hF z
  have hp := poisson_half_modulated h hf 1 (by norm_num)
  have he (m : ℤ) : _root_.fourier m ((1/2:ℝ) : UnitAddCircle) = (-1:ℂ)^m := by
    rw [fourier_coe_apply, ← Complex.exp_pi_mul_I, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  simp_rw [he,hv] at hp
  rw [image_eq_zero_of_notMem_tsupport (fun hh => (lt_irrefl (-1:ℝ)) (hf hh).1), mul_zero] at hp
  exact hp

#print axioms exists_averaged_gap_slice
#print axioms alternating_averaged_gap_zero
end Work2.Model
