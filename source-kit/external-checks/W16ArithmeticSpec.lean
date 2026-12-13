module

public import W12ActualCount
public import Work2.ArithmeticPhysicalBase
public import Work2.Model

@[expose] public section

/-!
Independent transcription of the arithmetic claims of v0.9.4, lines 85–124,
347–354 and 389–411. No import of the arithmetic terminal proofs. The shared
enumeration only supplies labels and finite search ranges. All cutoff tests,
translations, determinant, gap, pair and spacing predicates are specified here.
-/
noncomputable section
open Filter MeasureTheory Set Classical
open scoped Topology
namespace Work2.W16.Arith
open Work2.Arithmetic Work2.Arithmetic.CountBridge

def unfoldHeight (t : ℝ) := t * Real.log t / (2 * Real.pi)
def gamma (h : normalizedCounting) (i : ℕ) := (occurrenceOrder h i).height
def y (h : normalizedCounting) (i : ℕ) := unfoldHeight (gamma h i)

def halfDistance (z : ℝ) := Metric.infDist z (Set.range (fun k : ℤ => (k:ℝ)/2))

def anchors (h : normalizedCounting) (V : ℝ) :=
  ((ordinates h).prefixSites V).filter (fun i => 0 < y h i ∧ y h i ≤ V)

/-- Search up to y_i+M rather than stopping at V. The membership theorem
in the companion file removes the search bound entirely. -/
def partners (h : normalizedCounting) (i : ℕ) (M : ℝ) (P : ℝ → Prop) :=
  ((ordinates h).prefixSites (y h i + M)).filter (fun j =>
    i ≠ j ∧ |y h i - y h j| ≤ M ∧ P (y h i - y h j))

/-- The disjoint low-height class is necessary because the partner only
needs positive physical height, even when its unfolded position is ≤ 0. -/
def pairDensity (h : normalizedCounting) (M V : ℝ) (P : ℝ → Prop) : ℝ :=
  let high := ∑ i ∈ anchors h V, (partners h i M P).card
  let low := ((anchors h V ×ˢ (Finset.univ : Finset LowLabel)).filter (fun p =>
    let z := y h p.1 - unfoldHeight p.2.1.val
    |z| ≤ M ∧ P z)).card
  ((high+low : ℕ) : ℝ) / V

def short (h : normalizedCounting) (d V : ℝ) :=
  pairDensity h d V (fun _ => True)
def defect (h : normalizedCounting) (M δ V : ℝ) :=
  pairDensity h M V (fun z => δ ≤ halfDistance z)

/-- The real statement and the sequential assertion of Corollary 1. -/
def Stability : Prop :=
  ∀ rh : RiemannHypothesis, ∀ d ε : ℝ, d ∈ Ioo 0 (1/2) → ε > 0 →
    let h := actual_normalizedCounting rh
    let M := max 1 ((400000000/ε)^4)
    let r := min (1/M) ((1/2 - d)/2)
    ∃ V₀ : ℝ, ∀ V ∈ Ici V₀, short h d V ≥ ε →
      defect h (2*M) (r/2) V ≥ 1/M^2 ∧ defect h M r V ≥ 1/M^2

def Subsequence : Prop :=
  ∀ rh : RiemannHypothesis, ∀ V : ℕ → ℝ, Tendsto V atTop atTop →
    let h := actual_normalizedCounting rh
    (∀ M δ : ℝ, 0 < M → 0 < δ → Tendsto (defect h M δ ∘ V) atTop (𝓝 0)) →
    ∀ d ∈ Ioo (0:ℝ) (1/2), Tendsto (short h d ∘ V) atTop (𝓝 0)

def band {n : ℕ} (F : SchwartzMap (Fin n → ℝ) ℂ) : Prop :=
  let ft := fun ξ : Fin n → ℝ =>
    ∫ x : Fin n → ℝ, F x * Complex.exp
      (((-2*Real.pi * ∑ i, x i * ξ i : ℝ):ℂ) * Complex.I)
  IsCompact (tsupport ft) ∧ ∀ ξ ∈ tsupport ft, ∑ i, |ξ i| < 2

def sine (z : ℝ) := if z = 0 then 1 else Real.sin (Real.pi*z)/(Real.pi*z)

def Translated : Prop :=
  ∀ rh : RiemannHypothesis, ∀ n : ℕ, 1 ≤ n →
    ∀ F : SchwartzMap (Fin n → ℝ) ℂ, (n = 1 ∨ band F) →
    let h := actual_normalizedCounting rh
    Tendsto (fun V : ℝ =>
      (∫ u in Icc 0 V, ∑' a : Fin n ↪ FullSigned,
        F (fun i => unfoldHeight (fullSignedHeight h (a i)) - u)) / (V:ℂ))
      atTop (𝓝 (∫ x : Fin n → ℝ, F x *
        (Matrix.det (fun i j => sine (x i - x j)) : ℝ)))

def gaps (h : normalizedCounting) (τ V : ℝ) :=
  ((anchors h V).filter (fun i => halfDistance (y h (i+1) - y h i) ≥ τ)).card

def GapPremise (h : normalizedCounting) : Prop :=
  ∀ τ ∈ Ioi (0:ℝ), Tendsto (fun V : ℝ => (gaps h τ V : ℝ) / V) atTop (𝓝 0)

/-- Physical height cuts. The low and high branches partition the positive labels. -/
def low (T : ℝ) := (Finset.univ : Finset LowLabel).filter (fun p => p.1.val ≤ T)
def window (h : normalizedCounting) (a T : ℝ) :=
  ((ordinates h).prefixSites (unfoldHeight T)).filter (fun i => gamma h i ∈ Ioc a T)
def count (h : normalizedCounting) (T : ℝ) := (low T).card + (window h 0 T).card
def zeroOrder (t : ℝ) :=
  (analyticOrderAt riemannZeta (1/2 + (t:ℂ) * Complex.I)).toNat
def simples (h : normalizedCounting) (T : ℝ) :=
  ((low T).filter (fun i => zeroOrder i.1.val = 1)).card +
  ((window h 0 T).filter (fun i => zeroOrder (gamma h i) = 1)).card

/-- Include equal labels in the origin bin. The signed bin is (-Δ/2,Δ/2]. -/
def origin (h : normalizedCounting) (T M Δ : ℝ) : ℝ :=
  let w := window h (T / Real.log T ^ 2) T
  let N := ∑ i ∈ w, (w.filter (fun j =>
    let z := (gamma h j - gamma h i) * Real.log T / (2*Real.pi)
    |z| ≤ M ∧ z ∈ Ioc (-(Δ/2)) (Δ/2))).card
  (N:ℝ) / unfoldHeight T

def spacing (h : normalizedCounting) (T ℓ : ℝ) : ℕ :=
  let w := window h 0 T
  let near := fun s t : ℝ => |s-t| * Real.log T / (2*Real.pi) ∈ Ioc (0:ℝ) ℓ
  (∑ i ∈ w, (w.filter (fun j => i ≠ j ∧ near (gamma h j) (gamma h i))).card) +
    2 * (((low T) ×ˢ w).filter (fun p => near (gamma h p.2) p.1.1.val)).card +
    (((low T) ×ˢ (low T)).filter (fun p => p.1 ≠ p.2 ∧
      near p.1.1.val p.2.1.val)).card

def EssentialSimplicity (h : normalizedCounting) : Prop :=
  Tendsto (fun T => (simples h T : ℝ) / count h T) atTop (𝓝 1) ∧
  Tendsto (fun ℓ => Filter.limsup (fun T => (spacing h T ℓ : ℝ) / count h T) atTop)
    (𝓝[>] 0) (𝓝 0)

def Consequence : Prop :=
  ∀ rh : RiemannHypothesis,
    let h := actual_normalizedCounting rh
    GapPremise h →
    (∀ d ∈ Ioo (0:ℝ) (1/2), Tendsto (short h d) atTop (𝓝 0)) ∧
    (∀ Δ ∈ Ioc (0:ℝ) (1/2), ∀ M ∈ Ici (1:ℝ),
      Tendsto (fun T => origin h T M Δ) atTop (𝓝 1)) ∧
    EssentialSimplicity h
end Work2.W16.Arith
