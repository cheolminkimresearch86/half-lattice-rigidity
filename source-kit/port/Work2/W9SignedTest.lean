module

public import Work2.W9TupleTail
public import Work2.W9OnePointFull

@[expose] public section

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace Work2.Arithmetic
open Model

/-- Translation average of the full signed zero family, including all low
heights and multiplicities. Factorial sums are over injections of labels. -/
def signedTest {n : ℕ} (h : normalizedCounting) (F : SchwartzMap (Coordinates n) ℂ) (V : ℝ) :=
  (∫ u in Ioc 0 V,tupleSum (fun p : FullSigned => fullSignedLocation h p-u) F)/(V:ℂ)

def signedTuple {n : ℕ} (h : normalizedCounting) (F : SchwartzMap (Coordinates n) ℂ) (u : ℝ) :=
  tupleSum (fun p => fullSignedLocation h p-u) F

def sineTest {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) :=
  ∫ z : Coordinates n,F z*(sineDensity z:ℂ)

/-- The external restricted-correlation obligation is only at orders two through four.
The first-order signed average follows from the counting estimate. -/
def SignedStrictTwoThroughFour (h : normalizedCounting) : Prop :=
  ∀ {n : ℕ}, 2≤n → n≤4 → ∀ F : SchwartzMap (Model.Coordinates n) ℂ, Model.StrictTest F →
    Tendsto (signedTest h F) atTop (𝓝 (sineTest F))

theorem signed_first_limit (h : normalizedCounting) (hg : (ordinates h).SignedCellGrowth)
    (F : SchwartzMap (Coordinates 1) ℂ) : Tendsto (signedTest h F) atTop (𝓝 (sineTest F)) := by
  have he (u : ℝ) : tupleSum (fun p => fullSignedLocation h p-u) F =
      ∑' p : FullSigned,F (fun _ => fullSignedLocation h p-u) := by
    let e : (Fin 1 ↪ FullSigned) ≃ FullSigned := Equiv.embeddingUnique
    unfold tupleSum
    exact (e.symm.tsum_eq (fun l => F (fun i => fullSignedLocation h (l i)-u))).symm
  have href : sineTest F = ∫ x : Coordinates 1,F x := by
    have hd (x : Coordinates 1) : sineDensity x = 1 := by
      exact (Matrix.det_fin_one (fun i j : Fin 1 => Work2.sineKernel (x i-x j))).trans (by simp)
    simp only [sineTest,hd,Complex.ofReal_one,mul_one]
  rw [href]
  apply (full_one_point_limit h hg F).congr
  intro V
  simp only [signedTest,he]


#print axioms signed_first_limit
end Work2.Arithmetic
