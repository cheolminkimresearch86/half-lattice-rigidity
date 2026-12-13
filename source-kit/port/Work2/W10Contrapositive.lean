module

public import Work2.W10FullHeight
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

@[expose] public section

/-! Upper-density formulations. The conclusions use a fixed positive tolerance
and a positive limsup; they do not assert an ordinary density exists. -/
noncomputable section
open Filter
open scoped Topology
namespace Work2.Arithmetic
open Work2.W10

theorem gapCondition_of_nonpos_upper (h : normalizedCounting)
    (hg : ∀ τ : ℝ, 0<τ → Filter.limsup ((ordinates h).gapDensity τ) atTop ≤ 0) :
    GapCondition (ordinates h) := by
  intro τ hτ
  let Y := ordinates h
  have hN := (normalized_enumeration h).eventually_lt_const (show (1:ℝ)<2 by norm_num)
  have hub : atTop.IsBoundedUnder (·≤·) (Y.gapDensity τ) := by
    refine ⟨2,?_⟩
    change ∀ᶠ V : ℝ in atTop, Y.gapDensity τ V ≤ 2
    filter_upwards [hN,eventually_gt_atTop (0:ℝ)] with V hv hV
    apply le_trans _ hv.le
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _)) hV.le
  have hlo : ∀ᶠ V in atTop, 0≤Y.gapDensity τ V := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with V hV using div_nonneg (Nat.cast_nonneg _) hV.le
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht := Filter.eventually_lt_of_limsup_lt ((hg _ hτ).trans_lt hε) hub
  filter_upwards [hlo,ht] with V hv he
  rwa [Real.dist_eq,sub_zero,abs_of_nonneg hv]

theorem exceptional_gap_of_short_limsup (h : normalizedCounting) (hm : MomentThree (ordinates h))
    (hs : ArithmeticStability (ordinates h)) {d : ℝ} (hd : 0<d) (hd' : d<1/2)
    (hupper : 0<Filter.limsup ((ordinates h).shortDensity d) atTop) :
    ∃ τ : ℝ, 0<τ ∧ 0<Filter.limsup ((ordinates h).gapDensity τ) atTop := by
  by_contra! hn
  have ht := (zeta_gap_transfer h hm hs (gapCondition_of_nonpos_upper h hn)).1 d hd hd'
  simpa [ht.limsup_eq] using hupper

theorem exceptional_gap_of_nonsimple_limsup (h : normalizedCounting) (hm : MomentThree (ordinates h))
    (hs : ArithmeticStability (ordinates h))
    (hupper : 0 < Filter.limsup (fun T => 1-(fullSimple h T:ℝ)/fullCount h T) atTop) :
    ∃ τ : ℝ, 0<τ ∧ 0<Filter.limsup ((ordinates h).gapDensity τ) atTop := by
  by_contra! hn
  have ht := (full_height_ESH h hm hs (gapCondition_of_nonpos_upper h hn)).1
  have hn := (tendsto_const_nhds (x:=(1:ℝ))).sub ht
  simpa [hn.limsup_eq] using hupper

#print axioms exceptional_gap_of_nonsimple_limsup
end Work2.Arithmetic
