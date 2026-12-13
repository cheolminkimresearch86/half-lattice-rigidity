module

public import W16SafeGrid
public import W15Final

@[expose] public section

/-! The alternative evaluator retains the W14 schedules. Its two traversals
use primitive recursion on the arity and the bounded integer index. -/
namespace Work2.Arithmetic.CountBridge
open Work2.Arithmetic Work2.Model Work2.W8 Work2.Quantitative
namespace SafePeriod

def dyadic (n : ℕ) (K σ B ε : ℚ) (J : ℕ)
    (N : (Fin n → ℚ) → ℕ → ℕ → ℕ) : ℕ :=
  strictDyadicFloor n K B ε
    (max J (tensorGridFloorSafe n K σ (gridPrecisionQ n K B ε) N))

theorem dyadic_eq : dyadic = tensorDyadicBound := by
  funext n K σ B ε J N
  rw [dyadic, tensorGridFloorSafe_eq, tensorDyadicBound]

def small (ε : ℚ) (B : ℕ → ℚ) (J : ℕ → ℕ)
    (N : (n : ℕ) → (Fin n → ℚ) → ℕ → ℕ → ℕ) (i : CertificateTag) : ℕ :=
  dyadic i.order (rationalProbeK (ε/400) i) (rationalProbeMargin (ε/400) i)
    (B i.order) (accuracyQ (ε/400)/4) (J i.order) (N i.order)

def large (B : ℕ → ℚ) (J : ℕ → ℕ)
    (N : (n : ℕ) → (Fin n → ℚ) → ℕ → ℕ → ℕ) : ℕ :=
  dyadic 2 largePaperK (1/2) (B 2) (1/4) (J 2) (N 2)

theorem small_eq : small = smallTensorBound := by
  funext ε B J N i
  rw [small, dyadic_eq, smallTensorBound]
theorem large_eq : large = largeTensorBound := by
  funext B J N
  rw [large, dyadic_eq, largeTensorBound]
end SafePeriod

def singleRateFloorSafe (ε : ℚ) (N : (n : ℕ) → (Fin n → ℚ) → ℕ → ℕ → ℕ) : ℕ :=
  let J := physicalFloor N
  dyadicPeriodFloor ε (SafePeriod.small ε physicalCapQ J N) (SafePeriod.large physicalCapQ J N)

theorem singleRateFloorSafe_eq : singleRateFloorSafe = singleRateFloor := by
  funext ε N
  unfold singleRateFloorSafe
  rw [SafePeriod.small_eq, SafePeriod.large_eq]
  rfl

def effectiveV0Safe (ε : ℚ) : ℕ :=
  singleRateFloorSafe ε effectiveTensorModulusSafe

theorem effectiveV0Safe_eq (ε : ℚ) : effectiveV0Safe ε = effectiveV0 ε := by
  rw [effectiveV0Safe, singleRateFloorSafe_eq, effectiveTensorModulusSafe_eq, effectiveV0]

theorem effectiveTensorModulusSafe_spec (rh : RiemannHypothesis) :
    ∀ n, 2 ≤ n → n ≤ 4 → TensorModulusSpec rh n (effectiveTensorModulusSafe n) := by
  rw [effectiveTensorModulusSafe_eq]
  exact effectiveTensorModulus_spec rh

theorem effectiveV0Safe_spec (rh : RiemannHypothesis) (ε : ℚ) (he : 0<ε) :
    ∀ d : ℝ, 0<d → d<1/2 → ∀ V : ℝ, (effectiveV0Safe ε:ℝ) ≤ V →
      let h := actual_normalizedCounting rh
      let M := corollaryM ε
      let δ := radius M d
      (ε:ℝ)≤fullShortDensity h d V →
        M⁻¹^2≤fullDefectDensity h M δ V ∧ M⁻¹^2≤fullDefectDensity h (2*M) (δ/2) V := by
  rw [effectiveV0Safe_eq]
  exact effectiveV0_spec rh ε he
#print axioms effectiveV0Safe_spec
end Work2.Arithmetic.CountBridge
