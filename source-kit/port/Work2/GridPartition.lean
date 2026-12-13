module

public import Work2.FrequencyPartition
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Data.Finset.Pi

@[expose] public section

/-! Explicit half-open rational boxes, rational centers, and a support-independent
finite enumeration for the frequency integral. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace Work2.Arithmetic
open Model

def boxIndex {n : ℕ} (K : ℕ) (ξ : Coordinates n) : Fin n → ℤ := fun i => ⌊(K:ℝ)*ξ i⌋
def centerQ {n : ℕ} (K : ℕ) (j : Fin n → ℤ) : Fin n → ℚ := fun i => ((j i:ℚ)+1/2)/K
def center {n : ℕ} (K : ℕ) (j : Fin n → ℤ) : Coordinates n := fun i => centerQ K j i
def gridBox {n : ℕ} (K : ℕ) (j : Fin n → ℤ) : Set (Coordinates n) := boxIndex K ⁻¹' {j}

theorem box_measurable {n : ℕ} (K : ℕ) (j : Fin n → ℤ) : MeasurableSet (gridBox K j) := by
  apply MeasurableSet.preimage (measurableSet_singleton j)
  apply measurable_pi_lambda
  intro i
  exact (measurable_const.mul (measurable_pi_apply i)).floor

theorem boxes_disjoint {n : ℕ} (K : ℕ) : Pairwise (Function.onFun Disjoint (@gridBox n K)) := by
  intro i j hij
  exact Disjoint.preimage _ (Set.disjoint_singleton.mpr hij)

theorem center_error {n K : ℕ} (hK : 0 < K) (j : Fin n → ℤ) {ξ : Coordinates n}
    (hξ : ξ ∈ gridBox K j) : bandwidth (center K j - ξ) ≤ (n:ℝ)/(2*K) := by
  have hj : boxIndex K ξ = j := hξ
  subst j
  unfold bandwidth
  calc
    _ ≤ ∑ _i : Fin n, 1/(2*(K:ℝ)) := by
      apply Finset.sum_le_sum
      intro i _
      have hkp : (0:ℝ)<K := by exact_mod_cast hK
      have he : center K (boxIndex K ξ) i = ((⌊(K:ℝ)*ξ i⌋:ℝ)+1/2)/K := by
        simp [center, centerQ, boxIndex]
      rw [Pi.sub_apply, he, show ((⌊(K:ℝ)*ξ i⌋:ℝ)+1/2)/K - ξ i =
          (((⌊(K:ℝ)*ξ i⌋:ℝ)+1/2) - (K:ℝ)*ξ i)/K by field_simp <;> ring,
          abs_div, abs_of_pos hkp, show 1/(2*(K:ℝ)) = (1/2)/(K:ℝ) by ring]
      apply div_le_div_of_nonneg_right _ hkp.le
      rw [abs_le]
      constructor <;> linarith [Int.floor_le ((K:ℝ)*ξ i), Int.lt_floor_add_one ((K:ℝ)*ξ i)]
    _ = _ := by simp [div_eq_mul_inv]

def gridKeys (n K : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Icc (-(2*(K:ℤ))) (2*(K:ℤ)))

theorem covers_support {n K : ℕ} (ξ : Coordinates n) (hb : bandwidth ξ ≤ 2) :
    boxIndex K ξ ∈ gridKeys n K := by
  simp only [gridKeys, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have hi : |ξ i| ≤ 2 := (Finset.single_le_sum (f:=fun i => |ξ i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans hb
  obtain ⟨hl,hu⟩ := abs_le.mp hi
  have hK : (0:ℝ) ≤ K := Nat.cast_nonneg _
  change -(2*(K:ℤ)) ≤ ⌊(K:ℝ)*ξ i⌋ ∧ ⌊(K:ℝ)*ξ i⌋ ≤ 2*(K:ℤ)
  constructor
  · rw [Int.le_floor]; push_cast; nlinarith [mul_le_mul_of_nonneg_left hl hK]
  · apply Int.floor_le_iff.mpr; push_cast; nlinarith [mul_le_mul_of_nonneg_left hu hK]

end Work2.Arithmetic
