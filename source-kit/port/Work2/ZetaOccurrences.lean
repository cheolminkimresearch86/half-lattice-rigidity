module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp

@[expose] public section

/-! Actual critical-line zero occurrences, with multiplicity given by analytic order.
No enumeration of simple zeros and no oracle for their numerical locations is used. -/
noncomputable section
open Set Filter Topology
namespace Work2.Arithmetic

def leftPlane := {s : ℂ | s.re < 1}
def line (t : ℝ) : ℂ := 1/2 + (t : ℂ)*Complex.I

@[simp] theorem line_re (t : ℝ) : (line t).re = 1/2 := by simp [line]
@[simp] theorem line_im (t : ℝ) : (line t).im = t := by simp [line]
theorem line_injective : Function.Injective line := fun x y h => by simpa using congrArg Complex.im h

theorem zetaAnalytic : AnalyticOnNhd ℂ riemannZeta leftPlane := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt Complex.continuous_re continuous_const)
  intro z hz
  apply (differentiableAt_riemannZeta _).differentiableWithinAt
  rintro rfl
  exact (lt_irrefl (1:ℝ)) hz

theorem line_mem (t : ℝ) : line t ∈ leftPlane := by
  change (line t).re < 1
  rw [line_re]
  norm_num

private theorem zero_mem : (0:ℂ) ∈ leftPlane := by change (0:ℝ)<1; norm_num

theorem zeta_order_finite (t : ℝ) : (analyticOrderAt riemannZeta (line t)) ≠ ⊤ := by
  apply zetaAnalytic.analyticOrderAt_ne_top_of_isPreconnected (convex_halfSpace_re_lt 1).isPreconnected
    zero_mem (line_mem t)
  have hn : riemannZeta 0 ≠ 0 := by rw [riemannZeta_zero]; norm_num
  rw [(zetaAnalytic 0 zero_mem).analyticOrderAt_eq_zero.mpr hn]
  simp

def multiplicity (t : ℝ) : ℕ := (analyticOrderAt riemannZeta (line t)).toNat

theorem multiplicity_pos_iff (t : ℝ) : 0 < multiplicity t ↔ riemannZeta (line t) = 0 := by
  have h := (zetaAnalytic _ (line_mem t)).analyticOrderAt_eq_zero
  have he := ENat.coe_toNat (zeta_order_finite t)
  change 0 < (analyticOrderAt riemannZeta (line t)).toNat ↔ _
  rw [Nat.pos_iff_ne_zero]
  have hh : (analyticOrderAt riemannZeta (line t)).toNat = 0 ↔ (analyticOrderAt riemannZeta (line t)) = 0 := by
    constructor
    · intro h0; rw [← he, h0]; rfl
    · intro h0; rw [h0]; rfl
  exact (not_congr (hh.trans h)).trans not_not

theorem finite_line_zeros (a b : ℝ) :
    {t : ℝ | t ∈ Icc a b ∧ riemannZeta (line t) = 0}.Finite := by
  classical
  let K := line '' Icc a b
  have hK : IsCompact K := isCompact_Icc.image (by unfold line; fun_prop)
  have hKU : K ⊆ leftPlane := by rintro _ ⟨x,_,rfl⟩; exact line_mem x
  have hc := zetaAnalytic.eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_halfSpace_re_lt 1).isPreconnected
  have hne := hc.resolve_left (fun h => by have := h zero_mem; simp [riemannZeta_zero] at this)
  have hh := (codiscreteWithin_iff_locallyFiniteComplementWithin.mp hne)
  choose U hU hf using (fun (z : K) => hh z.val (hKU z.property))
  obtain ⟨T,hT⟩ := hK.elim_nhds_subcover' (fun z hz => U ⟨z,hz⟩) (fun z hz => hU ⟨z,hz⟩)
  have hFin := T.finite_toSet.biUnion (fun i _ => hf i)
  apply (hFin.preimage line_injective.injOn).subset
  rintro t ⟨ht, hz⟩
  have hmember : line t ∈ K := ⟨t,ht,rfl⟩
  obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp (hT hmember)
  exact mem_iUnion₂.mpr ⟨i,hi,hu,line_mem t,fun hn => hn hz⟩

/-- Under the manuscript RH assumption all positive non-real zeros are on this line. -/
theorem positive_zero_on_line (rh : RiemannHypothesis) {s : ℂ} (hs : riemannZeta s = 0)
    (hpos : 0 < s.im) : s = line s.im := by
  have htriv : ¬∃ n : ℕ, s = -2 * (n+1) := by
    rintro ⟨n,rfl⟩
    simp at hpos
  have h1 : s ≠ 1 := by rintro rfl; simp at hpos
  exact Complex.ext ((rh s hs htriv h1).trans (line_re _).symm) (line_im _).symm

end Work2.Arithmetic

#print axioms Work2.Arithmetic.multiplicity_pos_iff
#print axioms Work2.Arithmetic.positive_zero_on_line
