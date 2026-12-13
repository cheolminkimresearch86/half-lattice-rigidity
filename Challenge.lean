module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Order.OrderIsoNat
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Topology.Bornology.Real
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

/-! # Stationary point processes on the line

A label at a location x includes its occurrence number in the fiber at x.
Distinct labels can coincide in space. The factorial statistics use injections
of labels. The raw statistic includes the identical-label diagonal.
The Fourier band is strict and uses the negative 2πi convention.
-/
noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace Work2.Model

/-- A locally finite configuration, specified by its multiplicity at each location. -/
structure Config where
  mult : ℝ → ℕ
  locallyFinite : ∀ a b : ℝ, {x | x ∈ Icc a b ∧ mult x ≠ 0}.Finite

namespace Config

/-- Different indices in a fiber describe different occurrences at the same location. -/
abbrev Label (C : Config) := (x : ℝ) × Fin (C.mult x)

/-- Evaluation of a configuration on a spatial set, with multiplicities. -/
def count (C : Config) (s : Set ℝ) : ℝ≥0∞ := by
  classical
  exact ∑' x : ℝ, if x ∈ s then (C.mult x : ℝ≥0∞) else 0

/-- Real conversion of the count, used on bounded sets where local finiteness applies. -/
def realCount (C : Config) (s : Set ℝ) : ℝ := (C.count s).toReal

/-- The sum of point masses weighted by their natural multiplicities. -/
def countingMeasure (C : Config) : Measure ℝ :=
  Measure.sum (fun x : ℝ => (C.mult x : ℝ≥0∞) • Measure.dirac x)

/-- The ordinary evaluation sigma-algebra of counting measures. -/
instance : MeasurableSpace Config :=
  (inferInstance : MeasurableSpace (Measure ℝ)).comap countingMeasure

/-- Positive translation sends an occurrence at x to one at x+t. -/
def translate (C : Config) (t : ℝ) : Config where
  mult x := C.mult (x - t)
  locallyFinite a b := by
    apply ((C.locallyFinite (a - t) (b - t)).image (fun x : ℝ => x + t)).subset
    rintro x ⟨⟨ha, hb⟩, hpos⟩
    exact ⟨x - t, ⟨⟨sub_le_sub_right ha t, sub_le_sub_right hb t⟩, hpos⟩, sub_add_cancel _ _⟩

end Config
end Work2.Model
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology FourierTransform ENNReal
namespace Work2.Palomar.Process
open Model (Config)

/-- The normalized sine kernel with continuous extension one at zero. -/
def S (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.sin (Real.pi * x) / (Real.pi * x)

/-- Compact Fourier support in the open ℓ¹ ball of radius two, with phase −2πi x·ξ. -/
def band {n : ℕ} (F : SchwartzMap (Fin n → ℝ) ℂ) : Prop :=
  let transform := fun ξ : Fin n → ℝ => ∫ x : Fin n → ℝ,
    F x * Complex.exp (((-2 * Real.pi * ∑ i, x i * ξ i : ℝ) : ℂ) * Complex.I)
  IsCompact (tsupport transform) ∧ ∀ ξ ∈ tsupport transform, ∑ i, |ξ i| < 2

/-- The topological support lies in one translate of the half-integers. -/
def halfTranslate (C : Config) : Prop :=
  ∃ t : ℝ, ∀ x : ℝ, (∀ U : Set ℝ, IsOpen U → x ∈ U → 0 < C.countingMeasure U) →
    ∃ j : ℤ, x = t + (j : ℝ)/2

/-- Each location carries at most one label, with the empty configuration allowed. -/
def noRepeats (C : Config) : Prop :=
  Function.Injective (fun l : (x : ℝ) × Fin (C.mult x) => l.1)

/-- Associativity of the usual extended nonnegative real action. -/
theorem weightTower : IsScalarTower ℝ≥0∞ ℝ≥0∞ ℝ≥0∞ := IsScalarTower.right

/-- A point mass with a nonnegative weight, using the standard measure action. -/
def weightedAtom (w : ℝ≥0∞) (x : ℝ) : Measure ℝ :=
  @SMul.smul ℝ≥0∞ (Measure ℝ) (@Measure.instSMul ℝ ℝ≥0∞ _ _ weightTower) w (Measure.dirac x)

/-- The predicted reduced pair measure, with one self-pair atom at zero. -/
def pairLaw : Measure ℝ :=
  Measure.dirac 0 + Measure.sum fun j : ℤ =>
    weightedAtom (ENNReal.ofReal ((1-S ((j : ℝ)/2)^2)/2)) ((j : ℝ)/2)

/-- Displacements of magnitude at most M and distance at least δ from the half-integers. -/
def defectWindow (M δ : ℝ) : Set ℝ :=
  {u | |u| ≤ M ∧ δ ≤ Metric.infDist u (Set.range fun j : ℤ => (j : ℝ)/2)}

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Config)

/-- All real translates preserve the law and the mean measure is Lebesgue. -/
def baseline : Prop :=
  Measurable X ∧ (∀ t : ℝ, P.map X = P.map (fun ω => (X ω).translate t)) ∧
    P.bind (fun ω => (X ω).countingMeasure) = volume

/-- The count on each bounded measurable set has finite moment of order k. -/
def finiteMoment (k : ℕ) : Prop :=
  ∀ A : Set ℝ, MeasurableSet A → Bornology.IsBounded A →
    Integrable (fun ω => ((X ω).realCount A)^k) P

/-- The expected factorial sum over distinct labels agrees with the sine determinant. -/
def correlation (n : ℕ) : Prop :=
  ∀ F : SchwartzMap (Fin n → ℝ) ℂ, band F →
    (∫ ω, ∑' l : Fin n ↪ (X ω).Label, F (fun i => (l i).1) ∂P) =
      ∫ x : Fin n → ℝ, F x * (Matrix.det (fun i j : Fin n => S (x i - x j)) : ℂ)

/-- Agreement at every order from two through k. Unit intensity is part of the baseline. -/
def through (k : ℕ) : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ k → correlation P X n

/-- Expected ordered pair mass at displacements in A, anchored in [0,1), including self-pairs. -/
def raw (A : Set ℝ) : ℝ≥0∞ := by
  classical
  exact ∫⁻ ω, ∑' p : (X ω).Label × (X ω).Label,
    if p.1.1 ∈ Ico (0:ℝ) 1 ∧ p.2.1-p.1.1 ∈ A then (1 : ℝ≥0∞) else 0 ∂P

/-- Real pair mass anchored in [0,1), excluding identical labels and retaining collisions. -/
def factorial (A : Set ℝ) : ℝ := by
  classical
  exact (∫⁻ ω, ∑' l : Fin 2 ↪ (X ω).Label,
    if (l 0).1 ∈ Ico (0:ℝ) 1 ∧ (l 1).1-(l 0).1 ∈ A then (1 : ℝ≥0∞) else 0 ∂P).toReal

/-- Events invariant modulo null sets under every real translation have probability zero or one. -/
def ergodicity : Prop :=
  ∀ E : Set Config, MeasurableSet E →
    (∀ t : ℝ, (fun C : Config => C.translate t) ⁻¹' E =ᵐ[P.map X] E) →
    (P.map X) E = 0 ∨ (P.map X) E = 1

/-- With phase in [0,1/2), each cell contains only its own potential site. -/
def site (C : Config) (j : ℤ) : ℕ :=
  ⌊C.realCount (Ico ((j : ℝ)/2) ((j : ℝ)/2 + 1/2))⌋₊

/-- Average over distinct labels with rescaled anchor weight w, pair test f and divisor L. -/
def pairAverage (w f : SchwartzMap ℝ ℂ) (L : ℝ) (C : Config) : ℝ :=
  ((∑' l : Fin 2 ↪ C.Label, w ((l 0).1 / L) * f ((l 1).1 - (l 0).1)) / (L : ℂ)).re

end Work2.Palomar.Process
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology FourierTransform ENNReal
namespace Work2.Palomar
open Model (Config)
open Work2.Palomar.Process

/-- Half-lattice simplicity with the full reduced pair measure, including its diagonal. -/
theorem T1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Config) :
  baseline P X → finiteMoment P X 4 → (∀ᵐ ω ∂P, halfTranslate (X ω)) → through P X 4 →
    (∀ᵐ ω ∂P, noRepeats (X ω)) ∧ ∀ A : Set ℝ, MeasurableSet A → raw P X A = pairLaw A := by sorry

/-- Quantitative stability for the stated defect window, without lattice support. -/
theorem T2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Config) :
  baseline P X → finiteMoment P X 4 → through P X 4 →
    ∀ d ∈ Ioo (0 : ℝ) (1/2), ∀ M : ℝ, 1 ≤ M →
      factorial P X (defectWindow M (min (1/M) ((1/2-d)/2))) ≤ 1/M^2 →
      factorial P X (Icc (-d) d) ≤ 200000000 * M ^ (-(1/4:ℝ)) := by sorry

/-- A nonsimple process matching through order three, with collision intensity 1/16. -/
theorem P1 :
  ∃ (μ : Measure (ℝ × (ℤ → ℕ))) (Y : ℝ × (ℤ → ℕ) → Config),
    IsProbabilityMeasure μ ∧ baseline μ Y ∧ (∀ᵐ a ∂μ, halfTranslate (Y a)) ∧
    (∀ᵐ a ∂μ, ∀ x, (Y a).mult x ≤ 2) ∧ (∀ n, 1 ≤ n → n ≤ 3 → correlation μ Y n) ∧
    factorial μ Y {0} = 1/16 ∧ ¬ (∀ᵐ a ∂μ, noRepeats (Y a)) := by sorry

/-- Ergodic half-lattice simplicity using only third moments and orders two and three. -/
theorem C2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Config) :
  baseline P X → ergodicity P X → (∀ᵐ ω ∂P, halfTranslate (X ω)) →
  finiteMoment P X 3 → through P X 3 → ∀ᵐ ω ∂P, noRepeats (X ω) := by sorry

/-- The three-point confinement bound on all cells simultaneously. -/
theorem L1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Config) :
  baseline P X → finiteMoment P X 3 → (∀ᵐ ω ∂P, halfTranslate (X ω)) → correlation P X 3 →
  ∀ᵐ ω ∂P, (∀ j, site (X ω) j ≤ 2) ∧
    ∀ j k, site (X ω) j = 2 → (k-j)%2 = 1 → site (X ω) k = 0 := by sorry

/-- Fourth-order mean-square convergence of the normalized weighted pair statistic. -/
theorem L2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Config) :
  baseline P X → finiteMoment P X 4 → through P X 4 →
  ∀ (w f : SchwartzMap ℝ ℂ) (b B : ℝ), b < 1/2 →
    (∀ x, star (f x) = f x ∧ f (-x) = f x) →
    (∀ x, star (w x) = w x ∧ 0 ≤ (w x).re) → (∫ x, w x) = 1 →
    tsupport (𝓕 (f : ℝ → ℂ)) ⊆ Ioo (-b) b →
    tsupport (𝓕 (w : ℝ → ℂ)) ⊆ Icc (-B) B →
    ∃ U : ℝ → Lp ℝ 2 P, (∀ᶠ L in atTop, (fun ω => U L ω) =ᵐ[P]
      fun ω => pairAverage w f L (X ω)) ∧
      Tendsto U atTop (𝓝 (Lp.const 2 P (∫ u, (f u).re * (1 - S u ^ 2)))) := by sorry

end Work2.Palomar
end

noncomputable section
open Filter MeasureTheory Set Classical
open scoped Topology
namespace Work2.Palomar.Arith

/-- Signed unfolding t log |t| divided by 2π, using the real logarithm convention. -/
def unfoldHeight (t : ℝ) := t * Real.log t / (2 * Real.pi)

/-- The point on the critical line at physical height t. -/
def line (t : ℝ) : ℂ := 1/2 + (t : ℂ)*Complex.I

/-- The natural analytic order of the Riemann zeta function on the critical line at height t. -/
def multiplicity (t : ℝ) : ℕ := (analyticOrderAt riemannZeta (line t)).toNat

/-- Critical-line zero heights in (0,1]. Their unfolded values can be nonpositive. -/
def lowSites := {t : ℝ | 0 < t ∧ t ≤ 1 ∧ riemannZeta (line t)=0}

/-- Positive low zero heights with separate labels for analytic multiplicity. -/
abbrev LowLabel := Σ t : lowSites, Fin (multiplicity t.val)

/-- Labels above height one in lexicographic order of height and multiplicity index. -/
abbrev Occurrence := {a : ℝ ×ₗ ℕ // 1 < (ofLex a).1 ∧ (ofLex a).2 < multiplicity (ofLex a).1}

/-- Positive and reflected negative labels in the low and high height ranges. -/
abbrev FullSigned := (Bool × LowLabel) ⊕ (Bool × ℕ)

/-- The ordered list above height one, every low label, and exact finite prefixes.
Each arithmetic result asserts existence and applies to every such enumeration. -/
structure Catalogue where
  order : ℕ ≃o Occurrence
  lowEnum : Fintype LowLabel
  sites : ℝ → Finset ℕ
  mem : ∀ V i, i ∈ sites V ↔ unfoldHeight (ofLex (order i).val).1 ≤ V

/-- The physical height of high occurrence i in the ordered enumeration. -/
def gamma (h : Catalogue) (i : ℕ) := (ofLex (h.order i).val).1

/-- Recover the signed physical height, including the low-height class. -/
def fullSignedHeight (h : Catalogue) : FullSigned → ℝ :=
  Sum.elim (fun p => if p.1 then p.2.1.val else -p.2.1.val)
    (fun p => if p.1 then gamma h p.2 else -gamma h p.2)

/-- The unfolded coordinate of high occurrence i. -/
def y (h : Catalogue) (i : ℕ) := unfoldHeight (gamma h i)

/-- Euclidean distance to the nearest half-integer. -/
def halfDistance (z : ℝ) := Metric.infDist z (Set.range (fun k : ℤ => (k:ℝ)/2))

/-- Indices with unfolded coordinates in (0,V]. -/
def anchors (h : Catalogue) (V : ℝ) :=
  (h.sites V).filter (fun i => 0 < y h i ∧ y h i ≤ V)

/-- Search up to y_i+M, including partners beyond the anchor window. -/
def partners (h : Catalogue) (i : ℕ) (M : ℝ) (P : ℝ → Prop) :=
  (h.sites (y h i + M)).filter (fun j =>
    i ≠ j ∧ |y h i - y h j| ≤ M ∧ P (y h i - y h j))

/-- The disjoint low-height class is necessary because the partner only
needs positive physical height, even when its unfolded position is ≤ 0. -/
def pairDensity (h : Catalogue) (M V : ℝ) (P : ℝ → Prop) : ℝ :=
  let high := ∑ i ∈ anchors h V, (partners h i M P).card
  let low := ((anchors h V ×ˢ h.lowEnum.elems).filter (fun p =>
    let z := y h p.1 - unfoldHeight p.2.1.val
    |z| ≤ M ∧ P z)).card
  ((high+low : ℕ) : ℝ) / V

/-- Ordered distinct-label pairs of unfolded separation at most d per unit length, including ties. -/
def short (h : Catalogue) (d V : ℝ) :=
  pairDensity h d V (fun _ => True)

/-- Pair density within radius M and at least δ away from half-integer displacement. -/
def defect (h : Catalogue) (M δ V : ℝ) :=
  pairDensity h M V (fun z => δ ≤ halfDistance z)

/-- Real-parameter stability with a simultaneous lower bound on both defects. -/
def Stability (h : Catalogue) : Prop :=
  ∀ d ε : ℝ, d ∈ Ioo 0 (1/2) → ε > 0 →
    let M := max 1 ((400000000/ε)^4)
    let r := min (1/M) ((1/2 - d)/2)
    ∃ V₀ : ℝ, ∀ V ∈ Ici V₀, short h d V ≥ ε →
      defect h (2*M) (r/2) V ≥ 1/M^2 ∧ defect h M r V ≥ 1/M^2

/-- Along sequences with vanishing defects, every fixed short-pair density tends to zero. -/
def Subsequence (h : Catalogue) : Prop :=
  ∀ V : ℕ → ℝ, Tendsto V atTop atTop →
    (∀ M δ : ℝ, 0 < M → 0 < δ → Tendsto (defect h M δ ∘ V) atTop (𝓝 0)) →
    ∀ d ∈ Ioo (0:ℝ) (1/2), Tendsto (short h d ∘ V) atTop (𝓝 0)

/-- Compact Fourier support in the open ℓ¹ ball of radius two, with phase −2πi x·ξ. -/
def band {n : ℕ} (F : SchwartzMap (Fin n → ℝ) ℂ) : Prop :=
  let ft := fun ξ : Fin n → ℝ =>
    ∫ x : Fin n → ℝ, F x * Complex.exp
      (((-2*Real.pi * ∑ i, x i * ξ i : ℝ):ℂ) * Complex.I)
  IsCompact (tsupport ft) ∧ ∀ ξ ∈ tsupport ft, ∑ i, |ξ i| < 2

/-- The normalized sine kernel, extended by one at zero. -/
def sine (z : ℝ) := if z = 0 then 1 else Real.sin (Real.pi*z)/(Real.pi*z)

/-- Convergence of translated factorial averages, with unrestricted Schwartz tests in order one. -/
def Translated (h : Catalogue) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∀ F : SchwartzMap (Fin n → ℝ) ℂ, (n = 1 ∨ band F) →
    Tendsto (fun V : ℝ =>
      (∫ u in Icc 0 V, ∑' a : Fin n ↪ FullSigned,
        F (fun i => unfoldHeight (fullSignedHeight h (a i)) - u)) / (V:ℂ))
      atTop (𝓝 (∫ x : Fin n → ℝ, F x *
        (Matrix.det (fun i j => sine (x i - x j)) : ℝ)))

/-- Anchored consecutive gaps whose distance to the half-integers is at least τ. -/
def gaps (h : Catalogue) (τ V : ℝ) :=
  ((anchors h V).filter (fun i => halfDistance (y h (i+1) - y h i) ≥ τ)).card

/-- For every fixed positive τ the exceptional gap count is sublinear in unfolded length. -/
def GapPremise (h : Catalogue) : Prop :=
  ∀ τ ∈ Ioi (0:ℝ), Tendsto (fun V : ℝ => (gaps h τ V : ℝ) / V) atTop (𝓝 0)

/-- Physical height cuts. The low and high branches partition the positive labels. -/
def low (h : Catalogue) (T : ℝ) := h.lowEnum.elems.filter (fun p => p.1.val ≤ T)

/-- High labels with physical height in (a,T]. -/
def window (h : Catalogue) (a T : ℝ) :=
  (h.sites (unfoldHeight T)).filter (fun i => gamma h i ∈ Ioc a T)

/-- The number of positive zero occurrences through height T, including all multiplicities. -/
def count (h : Catalogue) (T : ℝ) := (low h T).card + (window h 0 T).card

/-- Analytic order of the critical-line zero at t, zero at a regular nonzero value. -/
def zeroOrder (t : ℝ) :=
  (analyticOrderAt riemannZeta (1/2 + (t:ℂ) * Complex.I)).toNat

/-- Number of simple zeros at positive heights at most T. -/
def simples (h : Catalogue) (T : ℝ) :=
  ((low h T).filter (fun i => zeroOrder i.1.val = 1)).card +
  ((window h 0 T).filter (fun i => zeroOrder (gamma h i) = 1)).card

/-- Include equal labels in the origin bin. The signed bin is (-Δ/2,Δ/2]. -/
def origin (h : Catalogue) (T M Δ : ℝ) : ℝ :=
  let w := window h (T / Real.log T ^ 2) T
  let N := ∑ i ∈ w, (w.filter (fun j =>
    let z := (gamma h j - gamma h i) * Real.log T / (2*Real.pi)
    |z| ≤ M ∧ z ∈ Ioc (-(Δ/2)) (Δ/2))).card
  (N:ℝ) / unfoldHeight T

/-- Ordered positive-height pairs through T with absolute normalized spacing in (0,ℓ]. -/
def spacing (h : Catalogue) (T ℓ : ℝ) : ℕ :=
  let w := window h 0 T
  let near := fun s t : ℝ => |s-t| * Real.log T / (2*Real.pi) ∈ Ioc (0:ℝ) ℓ
  (∑ i ∈ w, (w.filter (fun j => i ≠ j ∧ near (gamma h j) (gamma h i))).card) +
    2 * (((low h T) ×ˢ w).filter (fun p => near (gamma h p.2) p.1.1.val)).card +
    (((low h T) ×ˢ (low h T)).filter (fun p => p.1 ≠ p.2 ∧
      near p.1.1.val p.2.1.val)).card

/-- Density-one simplicity and vanishing limsup density as the positive spacing cutoff shrinks. -/
def EssentialSimplicity (h : Catalogue) : Prop :=
  Tendsto (fun T => (simples h T : ℝ) / count h T) atTop (𝓝 1) ∧
  Tendsto (fun ℓ => Filter.limsup (fun T => (spacing h T ℓ : ℝ) / count h T) atTop)
    (𝓝[>] 0) (𝓝 0)

/-- Short-pair decay, convergence of the origin-bin mass to one and essential simplicity. -/
def Consequence (h : Catalogue) : Prop :=
    (∀ d ∈ Ioo (0:ℝ) (1/2), Tendsto (short h d) atTop (𝓝 0)) ∧
    (∀ Δ ∈ Ioc (0:ℝ) (1/2), ∀ M ∈ Ici (1:ℝ),
      Tendsto (fun T => origin h T M Δ) atTop (𝓝 1)) ∧
    EssentialSimplicity h

/-- For positive rational ε the supplied height suffices for both defects for every admissible d. -/
def Uniform (h : Catalogue) (height : ℚ → ℕ) : Prop :=
  ∀ ε ∈ Ioi (0:ℚ),
    ∀ V ∈ Ici (height ε:ℝ), ∀ d ∈ Ioo (0:ℝ) (1/2),
    let M := max 1 ((400000000/(ε:ℝ))^4)
    let r := min (1/M) ((1/2-d)/2)
    short h d V ≥ (ε:ℝ) →
      defect h (2*M) (r/2) V ≥ 1/M^2 ∧ defect h M r V ≥ 1/M^2

/-- Includes different labels at zero distance, in both orientations. -/
def allNear (h : Catalogue) (T ℓ : ℝ) : ℕ :=
  let w := window h 0 T
  let near := fun s t : ℝ => |s-t| * Real.log T / (2*Real.pi) ≤ ℓ
  (∑ i ∈ w, (w.filter (fun j => i ≠ j ∧ near (gamma h j) (gamma h i))).card) +
    2 * (((low h T) ×ˢ w).filter (fun p => near (gamma h p.2) p.1.1.val)).card +
    (((low h T) ×ˢ (low h T)).filter (fun p => p.1 ≠ p.2 ∧
      near p.1.1.val p.2.1.val)).card

/-- Vanishing pair density at each fixed positive cutoff below one half, including ties. -/
def FixedCutoffs (h : Catalogue) : Prop :=
  ∀ ℓ ∈ Ioo (0:ℝ) (1/2), Tendsto (fun T => (allNear h T ℓ : ℝ) / count h T) atTop (𝓝 0)

/-- Lower endpoint of the high physical window. -/
def lowerCut (T : ℝ) := T/(Real.log T)^2

/-- Signed physical displacement at the common scale of height T. -/
def physical (T u t : ℝ) := (u-t)*Real.log T/(2*Real.pi)

/-- Both physical ordinates lie in the half-open high window. -/
def inWindow (γ : ℕ→ℝ) (T : ℝ) (i j : ℕ) :=
  lowerCut T<γ i ∧ γ i≤T ∧ lowerCut T<γ j ∧ γ j≤T

/-- AH-Pairs on bounded normalized displacements, with a common vanishing error scale. -/
def OrdinaryAHPairs (γ : ℕ→ℝ) := ∃ R : ℝ→ℝ,
  (∀ᶠ T : ℝ in atTop, 0<R T) ∧ (∃ A : ℝ, AntitoneOn R (Set.Ici A)) ∧
  Tendsto R atTop (𝓝 0) ∧ ∀ M : ℝ, 0<M → ∃ C : ℝ, 0≤C ∧ ∀ᶠ T : ℝ in atTop,
  ∀ i j : ℕ, inWindow γ T i j → |physical T (γ j) (γ i)|≤M →
    ∃ k : ℤ, |physical T (γ j) (γ i)-(k:ℝ)/2| ≤ (|(k:ℝ)|+1)*(C*R T)

/-- Strong AH-Pairs on bounded unscaled displacements with the faster error condition. -/
def StrongAHPairs (γ : ℕ→ℝ) := ∃ R : ℝ→ℝ,
  (∀ᶠ T : ℝ in atTop, 0<R T) ∧ (∃ A : ℝ, AntitoneOn R (Set.Ici A)) ∧
  Tendsto (fun T => R T * Real.log T) atTop (𝓝 0) ∧
  ∀ M : ℝ, 0<M → ∃ C : ℝ, 0≤C ∧ ∀ᶠ T : ℝ in atTop,
  ∀ i j : ℕ, inWindow γ T i j → |γ j-γ i|≤M →
    ∃ k : ℤ, |(k:ℝ)|≤C*Real.log T ∧ |physical T (γ j) (γ i)-(k:ℝ)/2| ≤ (|(k:ℝ)|+1)*(C*R T)

end Work2.Palomar.Arith
end

namespace Work2.Palomar
open Arith

/-- A single executable threshold for all admissible real d at each positive rational ε. -/
def height : ℚ → ℕ := by sorry

/-- Corollary 1. Simultaneous lower bounds on both defect densities. -/
theorem C1 (rh : RiemannHypothesis) :
    Nonempty Catalogue ∧ ∀ h : Catalogue, Stability h := by
  sorry

/-- Sequential conclusion of Corollary 1. -/
theorem C1Subsequence (rh : RiemannHypothesis) :
    Nonempty Catalogue ∧ ∀ h : Catalogue, Subsequence h := by
  sorry

/-- Lemma 3. Restricted correlations in each order, unrestricted in order one. -/
theorem L3 (rh : RiemannHypothesis) :
    Nonempty Catalogue ∧ ∀ h : Catalogue, Translated h := by
  sorry

/-- Theorem S2. One height works for every d in the open half interval. -/
theorem C1Effective (rh : RiemannHypothesis) :
    Nonempty Catalogue ∧ ∀ h : Catalogue, Uniform h height := by
  sorry

/-- Theorem 3. Assume the consecutive-gap condition. The fixed physical cutoff counts include ties. -/
theorem T3_ESH (rh : RiemannHypothesis) :
    Nonempty Catalogue ∧ ∀ h : Catalogue, GapPremise h →
      (Consequence h ∧ FixedCutoffs h) := by
  sorry

/-- AH-Pairs supplies the gap hypothesis of T3_ESH under RH. No converse is asserted. -/
theorem AHPairs (rh : RiemannHypothesis) :
    Nonempty Catalogue ∧ ∀ h : Catalogue,
      (StrongAHPairs (gamma h) → OrdinaryAHPairs (gamma h)) ∧
      (OrdinaryAHPairs (gamma h) → GapPremise h) := by
  sorry

end Work2.Palomar

namespace Work2.Palomar
open MeasureTheory Set
namespace Tensor

/-- A total integer threshold indexed by tensor order, rational frequencies, dilation and precision. -/
def modulus : (n : ℕ) → (Fin n → ℚ) → ℕ → ℕ → ℕ := by sorry

noncomputable section
/-- Nontrivial zeros of either sign, labelled separately up to their analytic multiplicity. -/
abbrev Occurrence :=
  Σ ρ : {s : ℂ // riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1},
      Fin (analyticOrderAt riemannZeta ρ.val).toNat

/-- Compact Fourier support strictly inside the open sum-of-absolute-frequencies band. -/
def band {n : ℕ} (F : SchwartzMap (Fin n → ℝ) ℂ) : Prop :=
  let ft := fun ξ : Fin n → ℝ =>
    ∫ x : Fin n → ℝ, F x * Complex.exp
      (((-2*Real.pi * ∑ i, x i * ξ i : ℝ):ℂ) * Complex.I)
  IsCompact (tsupport ft) ∧ ∀ ξ ∈ tsupport ft, ∑ i, |ξ i| < 2

/-- The normalized sine kernel, continuously extended at zero. -/
def sine (z : ℝ) := if z = 0 then 1 else Real.sin (Real.pi*z)/(Real.pi*z)

/-- The smooth frequency bump exp(-1/(1-4t²)) inside (-1/2,1/2), zero elsewhere. -/
def bump (t : ℝ) := expNegInvGlue (1-4*t^2)

/-- Squared modulus of the inverse transform of the unit-mass bump. -/
def chi (x : ℝ) : ℝ :=
  ‖∫ t, Complex.exp (((2*Real.pi*t*x:ℝ):ℂ)*Complex.I) * ((bump t / ∫ u, bump u : ℝ):ℂ)‖^2

/-- The rationally modulated tensor of the common dilated taper. -/
def probe {n : ℕ} (q : Fin n → ℚ) (D : ℕ) (x : Fin n → ℝ) : ℂ :=
  ∏ i, Complex.exp (((2*Real.pi*(q i:ℝ)*x i:ℝ):ℂ)*Complex.I) * (chi (x i / (D:ℝ)) : ℂ)

/-- The dyadic average over injections of labels, with fixed scale log(T)/(2π). -/
def measured {n : ℕ} (G : SchwartzMap (Fin n → ℝ) ℂ) (T : ℝ) : ℂ :=
  (∫ s in Icc T (2*T), ∑' a : Fin n ↪ Occurrence,
    G (fun i => ((a i).1.val.im - s) * Real.log T / (2 * Real.pi))) / (T:ℂ)

/-- The sine-process factorial integral. -/
def reference {n : ℕ} (G : SchwartzMap (Fin n → ℝ) ℂ) : ℂ :=
  ∫ x : Fin n → ℝ, G x * (Matrix.det (fun i j => sine (x i - x j)) : ℝ)
end
end Tensor

/-- Under RH, the supplied rate works at every real height above its threshold for orders 2–4. -/
theorem TensorAccuracy :
    RiemannHypothesis → ∀ n ∈ Icc (2:ℕ) 4, ∀ q : Fin n → ℚ, ∀ D m : ℕ,
    0 < D → 0 < m → (∑ i, (|q i|+1/(D:ℚ))) < 2 →
    ∃ G : SchwartzMap (Fin n → ℝ) ℂ,
      Tensor.band G ∧ (∀ x, G x = Tensor.probe q D x) ∧
      ∀ T ∈ Ici (Tensor.modulus n q D m:ℝ),
        ‖Tensor.measured G T - Tensor.reference G‖ ≤ 1/(m:ℝ) := by sorry
end Work2.Palomar
