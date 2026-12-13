module
public import Work2.W14TensorProbes
@[expose] public section

/-! Executable assembly of the maximum of per-tensor height bounds. The
correctness theorem is conditional on the specified individual bounds. -/
open Finset
namespace Work2.Arithmetic
open Model

def tensorGridFloor (n : ℕ) (K σ : ℚ) (e : ℕ)
    (N : (Fin n → ℚ) → ℕ → ℕ → ℕ) : ℕ :=
  let D := physicalTaper n K σ e
  let M := physicalMesh n K σ e
  max 2 ((tensorGridQ n M (tensorS σ)).sup (fun j => N (centerQ M j) D e))

theorem tensor_grid_floor_spec (h : normalizedCounting) (n : ℕ) (K : ℚ)
    {σ : ℚ} (hs : 0<σ) (e : ℕ) (he : 0<e) (N : (Fin n → ℚ) → ℕ → ℕ → ℕ)
    (hN : ∀ (q : Fin n → ℚ) (D m : ℕ), 0<D → 0<m → (∑ i, (|q i|+1/(D:ℚ)))<2 →
      ∀ G : SchwartzMap (Coordinates n) ℂ, StrictTest G →
      (∀ x, G x=∏ i,modulation (q i) (x i)*(Cutoffs.chi ((1/(D:ℝ))*x i):ℂ)) →
      ∀ T : ℝ, (N q D m:ℝ) ≤ T → ‖physicalTest h G T - sineTest G‖ ≤ 1/(m:ℝ))
    {T : ℝ} (hT : (tensorGridFloor n K σ e N:ℝ) ≤ T) :
    1<T ∧ GridAccuracy h n K σ e T := by
  let D := physicalTaper n K σ e
  let M := physicalMesh n K σ e
  let U := tensorGridQ n M (tensorS σ)
  let Y := U.sup (fun j => N (centerQ M j) D e)
  change ((max 2 Y : ℕ):ℝ) ≤ T at hT
  refine ⟨lt_of_lt_of_le ?_ hT, ?_⟩
  · exact_mod_cast (show 1 < max 2 Y by omega)
  intro j hj G hG hgj
  have hb := tensorGrid_width n K hs e j hj
  have hd := (physical_mesh_sizes n K hs e).1
  apply hN (centerQ M j) D e hd he hb G hG hgj T
  have hy : N (centerQ M j) D e ≤ Y :=
    le_sup (f:=fun j => N (centerQ M j) D e) hj
  exact (Nat.cast_le.mpr (hy.trans (le_max_right _ _))).trans hT

#print axioms tensorGridFloor
#print axioms tensor_grid_floor_spec
end Work2.Arithmetic
