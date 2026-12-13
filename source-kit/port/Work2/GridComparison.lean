module

public import Mathlib.Algebra.Field.Basic
public import Work2.AlternatingGrid
public import Work2.GridAnchoring
public import Work2.MimicPairs

@[expose] public section

/-! Alternating moment corrections integrate to zero against every admissible
absolute-coordinate test of the suspended process. -/
noncomputable section
open MeasureTheory Set Filter
namespace Work2.Suspension
open Model

private theorem parity_zpow (i : ℤ) : (Sharpness.parity i : ℂ) = (-1:ℂ)^i := by
  rcases Int.even_or_odd i with h|h
  · simp [Sharpness.parity,Int.even_iff.mp h,h.neg_one_zpow]
  · simp [Sharpness.parity,Int.odd_iff.mp h,h.neg_one_zpow]

def cyclicTerm (i j k : Fin 3) (D : ℤ → ℤ → ℝ) (s : Fin 3 → ℤ) : ℂ :=
  ((Sharpness.parity (s i) * D (s j) (s k) : ℝ) : ℂ)

theorem cyclicTerm_bound (i j k : Fin 3) {D : ℤ → ℤ → ℝ} {M : ℝ}
    (hb : ∀ a b, |D a b| ≤ M) (s : Fin 3 → ℤ) : ‖cyclicTerm i j k D s‖ ≤ M := by
  simp only [cyclicTerm,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  have hp : |Sharpness.parity (s i)| = 1 := by unfold Sharpness.parity; split_ifs <;> norm_num
  simpa [hp] using hb (s j) (s k)

theorem cyclicTerm_grid_zero (F : SchwartzMap (Coordinates 3) ℂ) (hF : StrictTest F)
    (i j k : Fin 3) (hji : j ≠ i) (hki : k ≠ i)
    {D : ℤ → ℤ → ℝ} {M : ℝ} (hb : ∀ a b, |D a b| ≤ M)
    (hshift : ∀ u v a, D (u+a) (v+a) = Sharpness.parity a * D u v) :
    (∑' s : Fin 3 → ℤ, cyclicTerm i j k D s * ∫ z, F (fun t => point z (s t)) ∂phaseLaw) = 0 := by
  let A := cyclicTerm i j k D
  let Q (s : Fin 3 → ℤ) : ℂ := (D (s j) (s k) : ℝ)
  have hA (s : Fin 3 → ℤ) : A s = (-1:ℂ)^(s i) * Q s := by simp [A,cyclicTerm,Q,parity_zpow]
  have hinv (s : Fin 3 → ℤ) (a : ℤ) : A (fun t => s t+a) = A s := by
    rw [hA,hA]
    dsimp [Q]
    rw [hshift, Complex.ofReal_mul, parity_zpow, zpow_add₀ (by norm_num)]
    have h2 : (-1:ℂ)^a * (-1)^a = 1 := by
      rw [← sq,← zpow_natCast, ← zpow_mul, mul_comm a, zpow_mul]
      norm_num
    linear_combination (-1:ℂ)^(s i) * (D (s j) (s k):ℂ) * h2
  have hbound := cyclicTerm_bound i j k hb
  rw [integral_grid_anchored j F A hbound hinv]
  apply mul_eq_zero_of_right
  have hsum := summable_anchored_weighted j F A hbound
  simp_rw [hA] at hsum ⊢
  exact anchored_alternating_zero F hF j i hji Q
    (fun s t h => by dsimp [Q]; rw [h j hji,h k hki]) hsum

#print axioms cyclicTerm_grid_zero
end Work2.Suspension
