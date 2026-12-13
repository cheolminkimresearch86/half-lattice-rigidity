module

public import W16ArithmeticSpec
public import Work2.W8ExplicitCutoff

@[expose] public section

/-! A manuscript-side contract. No reference to a candidate threshold,
rate, its proof, or the implementation of the transfer. The probe and
the critical-strip labels are constructed before any algorithm is supplied. -/
noncomputable section
open MeasureTheory Set
namespace Work2.W16.Effective
open Work2.Arithmetic.CountBridge Arith

abbrev Occurrence :=
  Σ ρ : {s : ℂ // riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1},
      Fin (analyticOrderAt riemannZeta ρ.val).toNat

def measured {n : ℕ} (G : SchwartzMap (Fin n → ℝ) ℂ) (T : ℝ) : ℂ :=
  (∫ s in Icc T (2*T), ∑' a : Fin n ↪ Occurrence,
    G (fun i => ((a i).1.val.im - s) * Real.log T / (2 * Real.pi))) / (T:ℂ)

def reference {n : ℕ} (G : SchwartzMap (Fin n → ℝ) ℂ) : ℂ :=
  ∫ x : Fin n → ℝ, G x * (Matrix.det (fun i j => sine (x i - x j)) : ℝ)

def probe {n : ℕ} (q : Fin n → ℚ) (D : ℕ) (x : Fin n → ℝ) : ℂ :=
  ∏ i, Complex.exp (((2*Real.pi*(q i:ℝ)*x i:ℝ):ℂ)*Complex.I) *
    (Cutoffs.chi (x i / (D:ℝ)) : ℂ)

abbrev Rate := (n : ℕ) → (Fin n → ℚ) → ℕ → ℕ → ℕ

def Accuracy (N : Rate) : Prop :=
  RiemannHypothesis → ∀ n ∈ Icc (2:ℕ) 4, ∀ q : Fin n → ℚ, ∀ D m : ℕ,
    0 < D → 0 < m → (∑ i, (|q i|+1/(D:ℚ))) < 2 →
    ∀ T ∈ Ici (N n q D m:ℝ), ∀ G : SchwartzMap (Fin n → ℝ) ℂ,
    band G → (∀ x, G x = probe q D x) →
      ‖measured G T - reference G‖ ≤ 1/(m:ℝ)

def Uniform (height : ℚ → ℕ) : Prop :=
  ∀ rh : RiemannHypothesis, ∀ ε ∈ Ioi (0:ℚ),
    ∀ V ∈ Ici (height ε:ℝ), ∀ d ∈ Ioo (0:ℝ) (1/2),
    let h := actual_normalizedCounting rh
    let M := max 1 ((400000000/(ε:ℝ))^4)
    let r := min (1/M) ((1/2-d)/2)
    short h d V ≥ (ε:ℝ) →
      defect h (2*M) (r/2) V ≥ 1/M^2 ∧ defect h M r V ≥ 1/M^2

end Work2.W16.Effective
