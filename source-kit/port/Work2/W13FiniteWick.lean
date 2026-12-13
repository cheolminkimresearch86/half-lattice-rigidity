module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic

@[expose] public section

/-! Finite mixed-moment aggregation. An error containing one vanishing
nonnegative factor vanishes when its other finitely many factors are
eventually bounded. This applies to large prime blocks and pair collisions. -/
noncomputable section
open Filter Finset
open scoped Topology
namespace Work2.Arithmetic

theorem vanishing_bounded_product {B : Type*} [Fintype B] (w : ℝ→B→ℝ) (z : ℝ→ℝ)
    (hw : ∀ t j,0≤w t j) (hz : ∀ t,0≤z t)
    (hB : ∀ j,∃ K : ℝ,∀ᶠ t in atTop,w t j≤K) (h : Tendsto z atTop (𝓝 0)) :
    Tendsto (fun t => z t*∏ j,w t j) atTop (𝓝 0) := by
  classical
  choose K hK using hB
  have he : ∀ᶠ t in atTop,∀ j,w t j≤K j := Filter.eventually_all.mpr hK
  apply squeeze_zero' (Eventually.of_forall fun t => mul_nonneg (hz t) (prod_nonneg fun j _ => hw t j))
  · filter_upwards [he] with t ht
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun j _ => hw t j) (fun j _ => ht j)) (hz t)
  · simpa using h.mul_const (∏ j,K j)

theorem vanishing_member_product {B : Type*} [Fintype B] (w : ℝ→B→ℝ)
    (hw : ∀ t j,0≤w t j) (hB : ∀ j,∃ K : ℝ,∀ᶠ t in atTop,w t j≤K)
    (i : B) (hi : Tendsto (fun t => w t i) atTop (𝓝 0)) :
    Tendsto (fun t => ∏ j,w t j) atTop (𝓝 0) := by
  classical
  let J := {j : B // j≠i}
  have hp (t : ℝ) : (∏ j,w t j)=w t i*∏ j : J,w t j.val := by
    rw [←Finset.mul_prod_erase univ _ (mem_univ i)]
    rw [Finset.prod_subtype (p:=fun j => j≠i) (univ.erase i) (by simp) (w t)]
  simp_rw [hp]
  exact vanishing_bounded_product _ _ (fun t j => hw t j.val) (fun t => hw t i) (fun j => hB j.val) hi

#print axioms vanishing_member_product
end Work2.Arithmetic
