module

public import Work2.PairExpectation
public import Work2.ConditionalCollision
public import Work2.PairProduct

@[expose] public section

/-! Conditional anchored pair expectation, keeping the phase and the lattice
occupations coupled. The invariant mark is attached before averaging anchors. -/
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal
namespace Work2.Model
open Work2.Windows
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

def singleParityEvent := vacant 1 ∪ vacant 0

theorem measurable_singleParityEvent : MeasurableSet singleParityEvent :=
  (measurableSet_vacant 1).union (measurableSet_vacant 0)

private theorem parity_shift_forward (k : ℤ) (N : ℤ → ℕ) (h : N ∈ singleParityEvent) :
    (fun j => N (j+k)) ∈ singleParityEvent := by
  have hmap (r : ℤ) (hr : N ∈ vacant r) (s : ℤ) (hs : (s+k)%2 = r) :
      (fun j => N (j+k)) ∈ vacant s := by
    intro j hj
    apply hr
    omega
  rcases h with h | h <;> by_cases hk : k%2=0
  · exact Or.inl (hmap 1 h 1 (by omega))
  · exact Or.inr (hmap 1 h 0 (by omega))
  · exact Or.inr (hmap 0 h 0 (by omega))
  · exact Or.inl (hmap 0 h 1 (by omega))

theorem parity_shift_iff (k : ℤ) (N : ℤ → ℕ) :
    (fun j => N (j+k)) ∈ singleParityEvent ↔ N ∈ singleParityEvent := by
  refine ⟨fun h => ?_, parity_shift_forward k N⟩
  simpa using parity_shift_forward (-k) (fun j => N (j+k)) h

private def parityMark (j : ℤ) := singleParityEvent.indicator (pairMark j)

private theorem parityMark_eq (j : ℤ) : parityMark j = (vacant 1).indicator (pairMark j) := by
  classical
  ext N
  by_cases h : N ∈ vacant 1
  · simp [parityMark, singleParityEvent, h]
  · by_cases h0 : N ∈ vacant 0
    · have hz : N 0=0 := h0 0 rfl
      by_cases hj : j=0 <;> simp [parityMark,singleParityEvent,h,h0,pairMark,distinctPairCount,
        Work2.falling2,hz,hj]
    · simp [parityMark,singleParityEvent,h,h0]

private theorem parityMark_odd (j : ℤ) (hj : j%2=1) (N : ℤ → ℕ) : parityMark j N = 0 := by
  rw [parityMark_eq]
  by_cases h : N ∈ vacant 1
  · have hz : N j=0 := h _ hj
    simp [h,pairMark,distinctPairCount, show j≠0 by omega,hz]
  · simp [h]

theorem anchored_pair_singleParity_marks (hX : Measurable X) (hu : UnitIntensity P X)
    (hstat : Stationary P X) (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported) (h₂ : LocalMoment P X 2)
    (w f : SchwartzMap ℝ ℂ) (F : SchwartzMap (Coordinates 2) ℂ)
    (hF : ∀ x, F x = w (x 0) * f (x 1 - x 0))
    (hw : tsupport (SchwartzMap.fourierTransformCLM ℝ w) ⊆ Ioo (-2) 2) (hw₀ : ∫ t, w t = 1) :
    (∫ ω in {ω | (X ω).occupation ∈ singleParityEvent}, (X ω).factorialSum F ∂P) =
      ∑' k : ℤ, f (k:ℝ) * (2 * (↑(∫ N in vacant 1, pairMark (2*k) N ∂occupationLaw P X) : ℂ)) := by
  classical
  let E := {ω | (X ω).occupation ∈ singleParityEvent}
  have hN : Measurable (fun ω => (X ω).occupation) := Config.measurable_occupation.comp hX
  have hmE : MeasurableSet E := measurable_singleParityEvent.preimage hN
  let Z := E.indicator (fun ω => (X ω).factorialSum F)
  obtain ⟨B,hB⟩ := pairMark_moments hX hstat h₂
  have hpm (j : ℤ) : Measurable (parityMark j) :=
    (measurable_pairMark j).indicator measurable_singleParityEvent
  have hnon (j : ℤ) (N : ℤ → ℕ) : 0 ≤ parityMark j N :=
    indicator_nonneg (fun _ _ => Nat.cast_nonneg _) _
  have hle (j : ℤ) (N : ℤ → ℕ) : parityMark j N ≤ pairMark j N := by
    by_cases hh : N ∈ singleParityEvent <;> simp [parityMark,hh, pairMark]
  have hbound (j : ℤ) : Integrable (fun ω => parityMark j (X ω).occupation) P ∧
      (∫ ω, parityMark j (X ω).occupation ∂P) ≤ B := by
    have hi := (hB j).1.mono' ((hpm j).comp hN).aestronglyMeasurable
      (ae_of_all P (fun ω => by simpa [Real.norm_eq_abs, abs_of_nonneg (hnon j _)] using hle j (X ω).occupation))
    exact ⟨hi, (integral_mono hi (hB j).1 (fun ω => hle j _)).trans (hB j).2⟩
  have hsamp : ∀ᵐ ω ∂P, HasSum (fun q : ℤ × ℤ => marked w (fun j : ℤ => f ((j:ℝ)/2))
      parityMark q (shiftEncode X q.2 ω)) (Z ω) := by
    filter_upwards [hasSum_anchored_pair hX hu hl w f F hF] with ω h
    by_cases he : (X ω).occupation ∈ singleParityEvent
    · have hs (i : ℤ) := (parity_shift_iff i _).mpr he
      have he' : ω ∈ E := he
      rw [show Z ω = (X ω).factorialSum F from Set.indicator_of_mem he' _]
      convert h using 1
      funext q
      by_cases hj : q.1=0 <;>
        simp [marked, shiftEncode, parityMark, hs, pairMark,distinctPairCount,hj,add_comm q.1 q.2]
    · have hs (i : ℤ) := (parity_shift_iff i _).not.mpr he
      have he' : ω ∉ E := he
      simpa [Z, he', marked, shiftEncode, parityMark, hs] using (hasSum_zero : HasSum (fun _ : ℤ × ℤ => (0:ℂ)) 0)
  have hres := expectation_marked hX hstat hl w hw hw₀ (fun j : ℤ => f ((j:ℝ)/2))
    (summable_half_samples f) parityMark hpm hnon hbound Z hsamp
  rw [show (∫ ω, Z ω ∂P) = ∫ ω in E, (X ω).factorialSum F ∂P from integral_indicator hmE] at hres
  rw [hres]
  let H (j : ℤ) := f ((j:ℝ)/2) * (2 * (↑(∫ ω, parityMark j (X ω).occupation ∂P) : ℂ))
  have heven : Function.support H ⊆ range (fun k : ℤ => 2*k) := by
    intro j hj
    have hmod : j%2=0 := by
      by_contra hh
      exact hj (by simp [H,parityMark_odd j (by omega)])
    exact ⟨j/2,by dsimp; omega⟩
  change ∑' j, H j = _
  rw [← (show Function.Injective (fun k : ℤ => 2*k) by intro x y h; dsimp at h; omega).tsum_eq heven]
  apply tsum_congr
  intro k
  have hac := integral_map (μ:=P) hN.aemeasurable (hpm (2*k)).aestronglyMeasurable
  have hmark : (∫ ω, parityMark (2*k) (X ω).occupation ∂P) =
      ∫ N in vacant 1, pairMark (2*k) N ∂occupationLaw P X := by
    rw [← hac, parityMark_eq, integral_indicator (measurableSet_vacant 1)]
    rfl
  simp [H, hmark]


/-- The active-site conditional mean is derived separately from the stationary
pair kernel by Windows.active_parity_mean. This identity applies to every
normalized bandlimited anchor, at any scale. -/
theorem anchored_pair_conditional [IsProbabilityMeasure P]
    (hX : Measurable X) (hu : UnitIntensity P X)
    (hstat : Stationary P X) (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported) (h₂ : LocalMoment P X 2)
    (w f : SchwartzMap ℝ ℂ) (F : SchwartzMap (Coordinates 2) ℂ)
    (hF : ∀ x, F x = w (x 0) * f (x 1 - x 0))
    (hw : tsupport (SchwartzMap.fourierTransformCLM ℝ w) ⊆ Ioo (-2) 2) (hw₀ : ∫ t, w t = 1)
    (hp : occupationLaw P X (vacant 1) ≠ 0)
    (ha : (∫ N, (N 0 : ℝ) ∂cond (occupationLaw P X) (vacant 1)) = 1) :
    (∫ ω in {ω | (X ω).occupation ∈ singleParityEvent}, (X ω).factorialSum F ∂P) =
      (2 * ((occupationLaw P X).real (vacant 1) : ℂ)) *
        ∑' k : ℤ, f (k : ℝ) *
          (↑((∫ N : ℤ → ℕ, (N 0 : ℝ) * N (2*k) ∂cond (occupationLaw P X) (vacant 1))
             - if k=0 then 1 else 0) : ℂ) := by
  let Q := occupationLaw P X
  let ν := cond Q (vacant 1)
  haveI : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (Config.measurable_occupation.comp hX).aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure ν := cond_isProbabilityMeasure hp
  have hn : Q.real (vacant 1) ≠ 0 := (ENNReal.toReal_pos hp (measure_ne_top Q _)).ne'
  have hmark (k : ℤ) : (∫ N in vacant 1, pairMark (2*k) N ∂Q) =
      Q.real (vacant 1) * ((∫ N : ℤ → ℕ, (N 0 : ℝ) * N (2*k) ∂ν) - if k=0 then 1 else 0) := by
    have hscale : (∫ N in vacant 1, pairMark (2*k) N ∂Q) =
        Q.real (vacant 1) * ∫ N, pairMark (2*k) N ∂ν := by
      simp only [ν, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, measureReal_def]
      field_simp [show (Q (vacant 1)).toReal ≠ 0 from hn]
    rw [hscale]
    congr 1
    by_cases hk : k=0
    · subst k
      have hi : Integrable (fun N : ℤ → ℕ => (N 0:ℝ)^2) ν := by
        exact ((occupationLaw_moment hX h₂ 0).restrict).smul_measure (ENNReal.inv_ne_top.mpr hp)
      have h1 : Integrable (fun N : ℤ → ℕ => (N 0:ℝ)) ν :=
        Integrable.of_integral_ne_zero (by change (∫ N, (N 0:ℝ) ∂ν) ≠ 0; rw [ha]; norm_num)
      have heq (N : ℤ → ℕ) : pairMark 0 N = (N 0:ℝ)^2-N 0 := by
        cases hv : N 0 <;> simp [pairMark,distinctPairCount,Work2.falling2,hv] <;> ring
      simp only [mul_zero, heq, if_pos rfl, ← sq, integral_sub hi h1]
      simp only [ite_true]
      rw [ha]
    · simp [pairMark,distinctPairCount,hk, show 2*k ≠ 0 by omega]
  rw [anchored_pair_singleParity_marks hX hu hstat hl h₂ w f F hF hw hw₀, ← tsum_mul_left]
  apply tsum_congr
  intro k
  change f _ * (2 * (↑(∫ N in vacant 1, pairMark (2*k) N ∂Q) : ℂ)) = _
  rw [hmark, Complex.ofReal_mul]
  ring

end Work2.Model

#print axioms Work2.Model.anchored_pair_singleParity_marks
#print axioms Work2.Model.anchored_pair_conditional

