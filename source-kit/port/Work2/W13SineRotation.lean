module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic

@[expose] public section
/-! Cyclic maximum increments for the finite real walks that occur in a
permutation cycle of the sine determinant. The maximum includes time zero. -/
noncomputable section
namespace Work2.Arithmetic

def prefixPeak : List ℝ → ℝ
  | [] => 0
  | a :: xs => max 0 (a + prefixPeak xs)

theorem prefixPeak_nonneg (xs : List ℝ) : 0 ≤ prefixPeak xs := by
  cases xs with
  | nil => rfl
  | cons a xs => exact le_max_left _ _

theorem sum_le_prefixPeak (xs : List ℝ) : xs.sum ≤ prefixPeak xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simpa only [List.sum_cons,prefixPeak] using (show a+xs.sum ≤ max 0 (a+prefixPeak xs) from
      (by linarith : a+xs.sum ≤ a+prefixPeak xs).trans (le_max_right _ _))

theorem prefixPeak_snoc (xs : List ℝ) (a : ℝ) :
    prefixPeak (xs++[a]) = max (prefixPeak xs) (xs.sum+a) := by
  induction xs with
  | nil => simp [prefixPeak]
  | cons b xs ih =>
    simp only [List.cons_append,prefixPeak,List.sum_cons,ih]
    rcases le_total (prefixPeak xs) (xs.sum+a) with h | h <;>
      rcases le_total 0 (b+prefixPeak xs) with h' | h' <;>
      simp_all [max_def] <;> (try split_ifs) <;> (try intro h) <;> linarith

/-- Move each member of the first list to the back once. At each step measure
the extra height attained at the last step of the rotated walk. -/
def rotationGains : List ℝ → List ℝ → ℝ
  | [], _ => 0
  | a::xs, ys => prefixPeak ((xs++ys)++[a]) - prefixPeak (xs++ys) +
      rotationGains xs (ys++[a])

theorem rotationGains_pos (xs ys : List ℝ) (ht : 0 ≤ xs.sum+ys.sum) :
    rotationGains xs ys = prefixPeak (ys++xs)-prefixPeak (xs++ys)+xs.sum := by
  induction xs generalizing ys with
  | nil => simp [rotationGains]
  | cons a xs ih =>
    have ht' : 0 ≤ xs.sum+(ys++[a]).sum := by simpa [add_comm,add_left_comm,add_assoc] using ht
    have hpeak : prefixPeak ((a::xs)++ys) = a+prefixPeak (xs++ys) := by
      simp only [List.cons_append,prefixPeak]
      apply max_eq_right
      have H := sum_le_prefixPeak (xs++ys)
      simp only [List.sum_append] at H
      simp only [List.sum_cons] at ht
      linarith
    simp only [rotationGains,ih _ ht',List.sum_cons,hpeak]
    simp only [List.append_assoc,List.singleton_append]
    ring

theorem rotationGains_neg (xs ys : List ℝ) (ht : xs.sum+ys.sum ≤ 0) :
    rotationGains xs ys = 0 := by
  induction xs generalizing ys with
  | nil => rfl
  | cons a xs ih =>
    have ht' : xs.sum+(ys++[a]).sum ≤ 0 := by simpa [add_comm,add_left_comm,add_assoc] using ht
    rw [rotationGains,ih _ ht',prefixPeak_snoc,max_eq_left]
    · ring
    · have H := prefixPeak_nonneg (xs++ys)
      simp only [List.sum_append] 
      simp only [List.sum_cons] at ht
      linarith

/-- The cyclic maximum-increment identity, valid at every finite order
including a repeated increment, a tie in the maximum, or zero total drift. -/
theorem sine_cycle_maximum_identity (xs : List ℝ) :
    rotationGains xs [] = max 0 xs.sum := by
  rcases le_total 0 xs.sum with h | h
  · rw [rotationGains_pos _ _ (by simpa using h),max_eq_right h]
    simp
  · rw [rotationGains_neg _ _ (by simpa using h),max_eq_left h]

#print axioms sine_cycle_maximum_identity
end Work2.Arithmetic
