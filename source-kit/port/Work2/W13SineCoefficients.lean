module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Tactic

@[expose] public section
/-! The subset coefficients in the symmetrised sine cumulant after
averaging the ranges of its paths. -/
open Finset
namespace Work2.Arithmetic

/-- Alternating number of partitions into nonempty blocks, cyclically ordered. -/
def cyclicPartitionCoefficient (n : ℕ) : ℝ :=
  ∑ k ∈ range n, (-1:ℝ)^k * k.factorial * Nat.stirlingSecond n (k+1)

theorem cyclicPartitionCoefficient_one : cyclicPartitionCoefficient 1 = 1 := by
  norm_num [cyclicPartitionCoefficient,Nat.stirlingSecond]

theorem cyclicPartitionCoefficient_succ_succ (n : ℕ) :
    cyclicPartitionCoefficient (n+2) = 0 := by
  let g (k : ℕ) : ℝ := (-1:ℝ)^k * k.factorial * Nat.stirlingSecond (n+1) k
  have telescopes (k : ℕ) :
      (-1:ℝ)^k * k.factorial * Nat.stirlingSecond (n+2) (k+1) = g k - g (k+1) := by
    simp only [g,Nat.stirlingSecond_succ_succ (n+1) k,Nat.factorial_succ,pow_succ]
    push_cast
    ring
  unfold cyclicPartitionCoefficient
  simp_rw [telescopes]
  rw [Finset.sum_range_sub']
  simp [g,Nat.stirlingSecond_eq_zero_of_lt (show n+1<n+2 by omega)]

/-- Two complementary proper subsets of sizes k,l carry opposite partial
frequencies. Their combined cyclic weights factor into two independent
alternating partition sums. -/
theorem sine_complement_coefficients (k l : ℕ) (hk : 0<k) (hl : 0<l)
    (hn : 3≤k+l) :
    (∑ a ∈ range k, ∑ b ∈ range l,
      ((-1:ℝ)^a * a.factorial * Nat.stirlingSecond k (a+1)) *
      ((-1:ℝ)^b * b.factorial * Nat.stirlingSecond l (b+1))) = 0 := by
  simp_rw [←Finset.mul_sum]
  rw [←Finset.sum_mul]
  change cyclicPartitionCoefficient k * cyclicPartitionCoefficient l=0
  rcases k with _ | (_ | k)
  · omega
  · rcases l with _ | (_ | l)
    · omega
    · omega
    · rw [cyclicPartitionCoefficient_succ_succ,mul_zero]
  · rw [cyclicPartitionCoefficient_succ_succ,zero_mul]

/-- Relative multiplicities of the two choices of distinguished block in a
cyclically ordered partition. -/
theorem sine_complement_fraction (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    (1/(a:ℝ)+1/(b:ℝ))/((a:ℝ)+b) = 1/((a:ℝ)*b) := by
  have hA : 0<(a:ℝ) := by exact_mod_cast ha
  have hB : 0<(b:ℝ) := by exact_mod_cast hb
  field_simp [hA.ne',hB.ne',(add_pos hA hB).ne']
  <;> ring

#print axioms cyclicPartitionCoefficient_succ_succ
#print axioms sine_complement_coefficients
#print axioms sine_complement_fraction
end Work2.Arithmetic
