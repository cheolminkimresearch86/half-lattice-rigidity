module

public import Work2.ArithmeticCountBase
public import Mathlib.Order.Filter.AtTopBot.Finite
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-! Height-only occurrence order, finite prefixes and the mean value identity.
Shared verbatim definitions are factored out of the downstream gap and AH modules. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Finset Filter
open scoped Topology
namespace Work2.W10
structure Ordinates where
  y : ℕ → ℝ
  positive : ∀ i, 0 < y i
  sorted : Monotone y
  diverges : Tendsto y atTop atTop

namespace Ordinates
theorem prefix_finite (Y : Ordinates) (V : ℝ) : {i | Y.y i ≤ V}.Finite := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Y.diverges.eventually (eventually_gt_atTop V))
  apply (Set.finite_lt_nat N).subset
  intro i hi
  exact lt_of_not_ge (fun h => not_lt_of_ge hi (hN i h))

def prefixSites (Y : Ordinates) (V : ℝ) := (Y.prefix_finite V).toFinset
@[simp] theorem mem_prefix (Y : Ordinates) (i : ℕ) (V : ℝ) : i ∈ Y.prefixSites V ↔ Y.y i ≤ V :=
  (Y.prefix_finite V).mem_toFinset

end Ordinates
theorem phi_chord {t u : ℝ} (ht : 1≤t) (hu : 1≤u) :
    ∃ z ∈ Set.uIcc t u, phi u-phi t = (u-t)*(Real.log z+1)/(2*Real.pi) := by
  wlog htu : t ≤ u generalizing t u
  · obtain ⟨z,hz,he⟩ := this hu ht (le_of_not_ge htu)
    refine ⟨z,Set.uIcc_comm u t ▸ hz,?_⟩
    linarith [show (u-t)*(Real.log z+1)/(2*Real.pi) = -((t-u)*(Real.log z+1)/(2*Real.pi)) by ring]
  rcases htu.eq_or_lt with h|h
  · subst u;exact ⟨t,by simp,by simp⟩
  · obtain ⟨z,hz,hz'⟩ := exists_deriv_eq_slope phi h (Real.continuous_mul_log.div_const _).continuousOn
      (fun x hx => (phi_deriv (by linarith [hx.1])).differentiableAt.differentiableWithinAt)
    rw [(phi_deriv (by linarith [hz.1] : 0<z)).deriv] at hz'
    have he := (eq_div_iff (sub_pos.mpr h).ne').mp hz'
    exact ⟨z,Set.uIcc_of_le htu ▸ ⟨hz.1.le,hz.2.le⟩,by rw [← he]; ring⟩

end Work2.W10
