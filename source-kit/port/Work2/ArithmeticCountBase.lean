module

public import Work2.ZetaOccurrences
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-! The common height, occurrence-count and normalization declarations used by the
ported counting and periodic-process modules. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Topology
namespace Work2.W10

def phi (t : ℝ) : ℝ := t*Real.log t/(2*Real.pi)

theorem phi_deriv {t : ℝ} (ht : 0<t) :
    HasDerivAt phi ((Real.log t + 1)/(2*Real.pi)) t := by
  unfold phi
  simpa [ht.ne'] using ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht.ne')).div_const (2*Real.pi)

theorem phi_strict : StrictMonoOn phi (Set.Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 1)
  · apply Continuous.continuousOn
    exact (Real.continuous_mul_log).div_const _
  · intro x hx
    have hx' : 1 < x := by simpa using hx
    rw [(phi_deriv (by linarith : 0<x)).deriv]
    have := Real.log_pos hx'
    positivity

theorem phi_infty : Tendsto phi atTop atTop := by
  exact (tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop).atTop_div_const (by positivity)

end Work2.W10
namespace Work2.Arithmetic
open Work2.W10

def unfolded (t : ℝ) : ℝ := t*Real.log t/(2*Real.pi)
def baseSites (V : ℝ) := {t : ℝ | 0 < t ∧ unfolded t ∈ Ioc 0 V ∧ riemannZeta (line t) = 0}

theorem baseSites_finite (V : ℝ) : (baseSites V).Finite := by
  refine (finite_line_zeros 0 (max (Real.exp 1) (2*Real.pi*V))).subset ?_
  rintro t ⟨ht, hy, hz⟩
  refine ⟨⟨ht.le, ?_⟩,hz⟩
  by_cases he : t ≤ Real.exp 1
  · exact he.trans (le_max_left _ _)
  · have hl := Real.log_le_log (Real.exp_pos 1) (le_of_not_ge he)
    rw [Real.log_exp] at hl
    have hub := (div_le_iff₀ (show 0 < 2*Real.pi by positivity)).mp hy.2
    apply le_trans _ (le_max_right _ _)
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hl)]

instance siteFinite (V : ℝ) : Finite (baseSites V) := (baseSites_finite V).to_subtype
abbrev BaseLabel (V : ℝ) := Σ t : baseSites V, Fin (multiplicity t.val)
instance baseFintype (V : ℝ) : Fintype (BaseLabel V) := Fintype.ofFinite _
def normalizedCounting : Prop :=
  Tendsto (fun V : ℝ => (Fintype.card (BaseLabel V):ℝ)/V) atTop (𝓝 1)

theorem phi_map_atTop : Filter.map phi atTop = atTop := by
  apply le_antisymm phi_infty
  intro S hS
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hS
  let A := max N 1
  apply Filter.eventually_atTop.mpr
  refine ⟨phi A,fun V hv => ?_⟩
  obtain ⟨T,hT,hTv⟩ := ((phi_infty.eventually_ge_atTop V).and (eventually_ge_atTop A)).exists
  have hi := intermediate_value_Icc hTv (f:=phi) (Real.continuous_mul_log.div_const _).continuousOn
  obtain ⟨u,hu,he⟩ := hi ⟨hv,hT⟩
  exact he ▸ hN u ((le_max_left N 1).trans hu.1)

end Work2.Arithmetic
