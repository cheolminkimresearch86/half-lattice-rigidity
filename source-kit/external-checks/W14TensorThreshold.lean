module

public import W14LargeGrid
public import W14StrictCutoff
public import W14Existence
public import Work2.W14TensorFloor

@[expose] public section

/-! Fully specified reduction to rational tensor moduli and effective moment caps.
The moduli are explicit parameters of a bridge, never implicit global inputs. -/
open Filter MeasureTheory
namespace Work2.Arithmetic.CountBridge
open Work2.Arithmetic Work2.Model Work2.W8 Work2.Quantitative

def TensorModulusSpec (rh : RiemannHypothesis) (n : ℕ)
    (N : (Fin n → ℚ) → ℕ → ℕ → ℕ) : Prop :=
  ∀ (q : Fin n → ℚ) (D m : ℕ), 0<D → 0<m → (∑ i, (|q i|+1/(D:ℚ)))<2 →
    ∀ G : SchwartzMap (Coordinates n) ℂ, StrictTest G →
    (∀ x, G x=∏ i,modulation (q i) (x i)*(Cutoffs.chi ((1/(D:ℝ))*x i):ℂ)) →
    ∀ T : ℝ, (N q D m:ℝ) ≤ T →
      ‖physicalTest (actual_normalizedCounting rh) G T - sineTest G‖ ≤ 1/(m:ℝ)

def tensorDyadicBound (n : ℕ) (K σ B ε : ℚ) (J : ℕ)
    (N : (Fin n → ℚ) → ℕ → ℕ → ℕ) : ℕ :=
  strictDyadicFloor n K B ε
    (max J (tensorGridFloor n K σ (gridPrecisionQ n K B ε) N))

theorem tensor_dyadic_bound_spec {n : ℕ} (rh : RiemannHypothesis)
    (F : SchwartzMap (Coordinates n) ℂ) {K σ B ε : ℚ} (hK : 0≤K) (he : 0<ε)
    (hf : ∀ x, ‖F x‖ ≤ (K:ℝ)*∏ i,(1+‖x i‖)^(-(6:ℝ)))
    (hs : StrictTest F) (hσ : 0<σ)
    (hm : ∀ ξ ∈ Function.support (fourier F), bandwidth ξ ≤ 2-(σ:ℝ)) (J : ℕ)
    (hb : ∀ T : ℝ,(J:ℝ)≤T → physicalMeanWeight (actual_normalizedCounting rh) n T≤(B:ℝ))
    (N : (Fin n → ℚ) → ℕ → ℕ → ℕ) (hN : TensorModulusSpec rh n N)
    {T : ℝ} (ht : (tensorDyadicBound n K σ B ε J N:ℝ)≤T) :
    ‖dyadicAverage (signedTuple (actual_normalizedCounting rh) F) T - sineTest F‖ ≤ (ε:ℝ) := by
  unfold tensorDyadicBound at ht
  refine strict_dyadic_floor_spec rh F hK he hf hs _
    (fun T' h => hb T' ((Nat.cast_le.mpr (le_max_left _ _)).trans h)) ?_ ht
  intro T' h
  obtain ⟨ht',hg⟩ := tensor_grid_floor_spec (actual_normalizedCounting rh) n K hσ
    (gridPrecisionQ n K B ε) (tensorPrecision_pos _ _ _ _) N hN
    ((Nat.cast_le.mpr (le_max_right _ _)).trans h)
  have hB := hb T' ((Nat.cast_le.mpr (le_max_left _ _)).trans h)
  exact (grid_physical_accuracy _ F hK hf hσ hm he ht' hB hg).trans (by
    have he' : 0 < (ε:ℝ) := by exact_mod_cast he
    linarith)

def smallTensorBound (ε : ℚ) (B : ℕ → ℚ) (J : ℕ → ℕ)
    (N : (n : ℕ) → (Fin n → ℚ) → ℕ → ℕ → ℕ) (i : CertificateTag) : ℕ :=
  tensorDyadicBound i.order (rationalProbeK (ε/400) i) (rationalProbeMargin (ε/400) i)
    (B i.order) (accuracyQ (ε/400)/4) (J i.order) (N i.order)

def largeTensorBound (B : ℕ → ℚ) (J : ℕ → ℕ)
    (N : (n : ℕ) → (Fin n → ℚ) → ℕ → ℕ → ℕ) : ℕ :=
  tensorDyadicBound 2 largePaperK (1/2) (B 2) (1/4) (J 2) (N 2)

def tensorPeriodFloor (ε : ℚ) (B : ℕ → ℚ) (J : ℕ → ℕ)
    (N : (n : ℕ) → (Fin n → ℚ) → ℕ → ℕ → ℕ) : ℕ :=
  dyadicPeriodFloor ε (smallTensorBound ε B J N) (largeTensorBound B J N)

theorem rational_corollary_from_tensor_rates (rh : RiemannHypothesis) (d : ℝ)
    (hd : 0<d) (hd' : d<1/2) (ε : ℚ) (he : 0<ε)
    (B : ℕ → ℚ) (J : ℕ → ℕ)
    (N : (n : ℕ) → (Fin n → ℚ) → ℕ → ℕ → ℕ)
    (hb : ∀ n, 2≤n → n≤4 → ∀ T : ℝ, (J n:ℝ)≤T →
      physicalMeanWeight (actual_normalizedCounting rh) n T ≤ (B n:ℝ))
    (hN : ∀ n, 2≤n → n≤4 → TensorModulusSpec rh n (N n))
    {V : ℝ} (hV : (tensorPeriodFloor ε B J N:ℝ)≤V) :
    let h := actual_normalizedCounting rh
    let M := corollaryM ε
    let δ := radius M d
    (ε:ℝ)≤fullShortDensity h d V →
      M⁻¹^2≤fullDefectDensity h M δ V ∧ M⁻¹^2≤fullDefectDensity h (2*M) (δ/2) V := by
  refine rational_corollary_from_dyadic rh d hd hd' ε he
    (smallTensorBound ε B J N) (largeTensorBound B J N) ?_ hV
  unfold DyadicRows
  by_cases hu : ε ≤ 25
  · rw [dite_eq_left hu]
    intro i hi T ht
    let P := rationalProbe (smallQ_pos he) (smallQ_le hu) i
    have hi' : i.order ≤ 4 := P.order_le_four
    obtain ⟨hk,hf⟩ := rationalProbe_decay (smallQ_pos he) (smallQ_le hu) i
    obtain ⟨hs,hm⟩ := rationalProbe_margin (smallQ_pos he) (smallQ_le hu) i
    have hp : 0 < accuracyQ (ε/400)/4 := by unfold accuracyQ; positivity
    have hx := tensor_dyadic_bound_spec rh P.test hk hp hf P.strict hs hm (J i.order)
      (hb _ hi hi') (N i.order) (hN _ hi hi') ht
    simpa using hx
  · rw [dite_eq_right hu]
    intro T ht
    have hx := tensor_dyadic_bound_spec rh largePaperTest largePaperK_nonneg
      (show 0<(1/4:ℚ) by norm_num) largePaperTest_decay largePaperTest_strict
      (by norm_num) largePaperTest_margin (J 2) (hb 2 (by decide) (by decide))
      (N 2) (hN 2 (by decide) (by decide)) ht
    simpa using hx

#print axioms tensor_dyadic_bound_spec
#print axioms tensorPeriodFloor
#print axioms rational_corollary_from_tensor_rates
end Work2.Arithmetic.CountBridge
