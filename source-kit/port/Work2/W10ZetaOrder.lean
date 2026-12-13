module

public import Work2.ArithmeticOrdinatesBase
public import Mathlib.Order.OrderIsoNat
public import Mathlib.Data.Prod.Lex

@[expose] public section

/-! A global ordered enumeration of actual occurrences with positive unfolded
coordinate, derived from the finite zeta base-period labels and count asymptotic. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter Set
open scoped Topology
namespace Work2.Arithmetic
open Work2.W10

abbrev Occurrence := {a : ℝ ×ₗ ℕ // 1 < (ofLex a).1 ∧ (ofLex a).2 < multiplicity (ofLex a).1}
def Occurrence.height (a : Occurrence) : ℝ := (ofLex a.val).1
def Occurrence.y (a : Occurrence) : ℝ := unfolded a.height

theorem Occurrence.hpos (a : Occurrence) : 0<a.y :=
  div_pos (mul_pos (lt_trans zero_lt_one a.property.1) (Real.log_pos a.property.1)) (by positivity)

theorem Occurrence.height_mono : Monotone Occurrence.height :=
  fun _ _ h => (Prod.Lex.le_iff'.mp h).1

theorem Occurrence.y_mono : Monotone Occurrence.y :=
  fun a b hab => phi_strict.monotoneOn a.property.1.le b.property.1.le (Occurrence.height_mono hab)

def boundedEquiv (V : ℝ) : {a : Occurrence // a.y≤V} ≃ BaseLabel V where
  toFun a := ⟨⟨a.val.height, lt_trans zero_lt_one a.val.property.1, ⟨a.val.hpos,a.property⟩,
    (multiplicity_pos_iff _).mp (lt_of_le_of_lt (Nat.zero_le _) a.val.property.2)⟩,
    ⟨(ofLex a.val.val).2,a.val.property.2⟩⟩
  invFun b := ⟨⟨toLex (b.1.val,b.2.val),by
    refine ⟨?_,b.2.isLt⟩
    have ht := b.1.property.1
    have hp := b.1.property.2.1.1
    change 0 < b.1.val*Real.log b.1.val/(2*Real.pi) at hp
    apply (Real.log_pos_iff ht.le).mp
    by_contra! hn
    exact (not_le_of_gt hp) (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ht.le hn) (by positivity))⟩,b.1.property.2.1.2⟩
  left_inv := by rintro ⟨⟨a,ha⟩,h⟩;rfl
  right_inv := by rintro ⟨a,i⟩;rfl

theorem finite_bounded (V : ℝ) : {a : Occurrence | a.y≤V}.Finite := by
  exact Set.finite_coe_iff.mp (Finite.of_equiv (BaseLabel V) (boundedEquiv V).symm)

theorem lower_finite (a : Occurrence) : (Set.Iic a).Finite :=
  (finite_bounded a.y).subset (fun _ h => Occurrence.y_mono h)

def rank (a : Occurrence) := (Set.Iic a).ncard

theorem rank_strict : StrictMono rank := fun _ b h =>
  Set.ncard_lt_ncard (Set.Iic_ssubset_Iic.mpr h) (lower_finite b)

def rankIso : Occurrence ≃o Set.range rank where
  toEquiv := Equiv.ofInjective rank rank_strict.injective
  map_rel_iff' := rank_strict.le_iff_le

theorem occurrence_infinite (h : normalizedCounting) : Infinite Occurrence := by
  by_contra hf
  letI : Finite Occurrence := not_infinite_iff_finite.mp hf
  letI := Fintype.ofFinite Occurrence
  have hl : ∀ᶠ V : ℝ in atTop, 1/2 < (Fintype.card (BaseLabel V):ℝ)/V :=
    h.eventually_const_lt (by norm_num)
  obtain ⟨V,hV,hN⟩ := (hl.and (eventually_gt_atTop (2*(Fintype.card Occurrence:ℝ)+1))).exists
  have hpos : 0<V := by linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card Occurrence)]
  have hc := Fintype.card_le_of_injective
    (fun b : BaseLabel V => ((boundedEquiv V).symm b).val)
    (Subtype.val_injective.comp (boundedEquiv V).symm.injective)
  have hb := (lt_div_iff₀ hpos).mp hV
  linarith [show (Fintype.card (BaseLabel V):ℝ) ≤ Fintype.card Occurrence by exact_mod_cast hc]

def occurrenceOrder (h : normalizedCounting) : ℕ ≃o Occurrence := by
  letI := occurrence_infinite h
  letI : Infinite (Set.range rank) := Infinite.of_injective rankIso rankIso.injective
  exact (Nat.Subtype.orderIsoOfNat _).trans rankIso.symm

def ordinates (h : normalizedCounting) : Ordinates where
  y i := ((occurrenceOrder h) i).y
  positive i := Occurrence.hpos _
  sorted := Occurrence.y_mono.comp (occurrenceOrder h).monotone
  diverges := by
    rw [tendsto_atTop]
    intro V
    have hf := (finite_bounded V).preimage (occurrenceOrder h).injective.injOn
    obtain ⟨k,hk⟩ := hf.bddAbove
    filter_upwards [eventually_gt_atTop k] with n hn
    by_contra! h
    exact (not_le_of_gt hn) (hk h.le)

def prefixEquiv (h : normalizedCounting) (V : ℝ) :
    ↥((ordinates h).prefixSites V) ≃ BaseLabel V :=
  (Equiv.subtypeEquiv (occurrenceOrder h).toEquiv (fun n => (ordinates h).mem_prefix n V)).trans (boundedEquiv V)

theorem normalized_enumeration (h : normalizedCounting) :
    Tendsto (fun V : ℝ => (((ordinates h).prefixSites V).card:ℝ)/V) atTop (𝓝 1) := by
  apply h.congr
  intro V
  rw [← Fintype.card_congr (prefixEquiv h V),Fintype.card_coe]

theorem ordinate_eq_phi (h : normalizedCounting) (i : ℕ) :
    (ordinates h).y i = phi ((occurrenceOrder h i).height) := rfl

#print axioms normalized_enumeration
#print axioms prefixEquiv
end Work2.Arithmetic
