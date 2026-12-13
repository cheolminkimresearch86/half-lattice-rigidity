module

public import Mathlib.Data.Real.Basic
public import Mathlib.Logic.Equiv.Basic

@[expose] public section
/-! Separate strictly positive and strictly negative labels by a height-reversing involution. -/
noncomputable section
namespace Work2.Arithmetic.Weil.Native

def signedPartition {A : Type*} (height : A → ℝ) (flip : A → A)
    (twice : Function.Involutive flip) (negHeight : ∀ p, height (flip p) = -height p)
    (noncentral : ∀ p, height p ≠ 0) :
    Bool × {p : A // 0 < height p} ≃ A where
  toFun p := if p.1 then p.2.val else flip p.2.val
  invFun p := if hp : 0 < height p then (true,⟨p,hp⟩)
    else (false,⟨flip p,by
      rw [negHeight,neg_pos]
      exact lt_of_le_of_ne (not_lt.mp hp) (noncentral p)⟩)
  left_inv := by
    rintro ⟨b,⟨p,hp⟩⟩
    cases b <;> simp [hp,negHeight,twice p,not_lt_of_ge hp.le]
  right_inv p := by
    by_cases hp : 0 < height p <;> simp [hp,twice p]

theorem signedPartition_height {A : Type*} (height : A → ℝ) (flip : A → A)
    (twice : Function.Involutive flip) (negHeight : ∀ p, height (flip p) = -height p)
    (noncentral : ∀ p, height p ≠ 0) (p : Bool × {p : A // 0<height p}) :
    height (signedPartition height flip twice negHeight noncentral p) =
      if p.1 then height p.2.val else -height p.2.val := by
  rcases p with ⟨b,p⟩
  cases b <;> simp [signedPartition,negHeight]

#print axioms signedPartition
end Work2.Arithmetic.Weil.Native
