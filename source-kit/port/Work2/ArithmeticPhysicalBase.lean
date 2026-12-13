module

public import Work2.W9SignedWindows
public import Work2.W10ZetaOrder

@[expose] public section

/-! Physical height and the frozen positive/negative occurrence indexing, including
low zeros and actual scaled-cell membership. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Finset Filter
namespace Work2.Arithmetic
open Work2.W10
def lowSites := {t : ℝ | 0 < t ∧ t ≤ 1 ∧ riemannZeta (line t)=0}
theorem lowFinite : lowSites.Finite := (finite_line_zeros 0 1).subset
  (fun _ h => ⟨⟨h.1.le,h.2.1⟩,h.2.2⟩)
instance : Finite lowSites := lowFinite.to_subtype
abbrev LowLabel := Σ t : lowSites, Fin (multiplicity t.val)
instance : Fintype LowLabel := Fintype.ofFinite _

def lowPrefix (T : ℝ) : Finset LowLabel := univ.filter (fun i => i.1.val≤T)
abbrev LowSigned := Bool × LowLabel
abbrev FullSigned := LowSigned ⊕ W10.Ordinates.SignedLabel

def fullSignedLocation (h : normalizedCounting) : FullSigned → ℝ :=
  Sum.elim (fun p => if p.1 then unfolded p.2.1.val else -unfolded p.2.1.val) (ordinates h).signed

def fullSignedHeight (h : normalizedCounting) : FullSigned → ℝ :=
  Sum.elim (fun p => if p.1 then p.2.1.val else -p.2.1.val)
    (fun p => if p.1 then (occurrenceOrder h p.2).height else -(occurrenceOrder h p.2).height)

theorem fullSignedLocation_eq (h : normalizedCounting) (p : FullSigned) :
    fullSignedLocation h p=phi (fullSignedHeight h p) := by
  rcases p with ⟨b,q⟩|⟨b,i⟩ <;> cases b <;>
    simp [fullSignedLocation,fullSignedHeight,Ordinates.signed,ordinate_eq_phi,unfolded,phi] <;> ring

def highPrefix (h : normalizedCounting) (S : ℝ) := (ordinates h).prefixSites (phi S)

theorem mem_highPrefix (h : normalizedCounting) {i : ℕ} {S : ℝ} (hS : 1≤S) :
    i∈highPrefix h S ↔ (occurrenceOrder h i).height≤S := by
  rw [highPrefix,Ordinates.mem_prefix,ordinate_eq_phi]
  exact phi_strict.le_iff_le ((occurrenceOrder h i).property.1.le) hS

theorem high_card (h : normalizedCounting) (S : ℝ) :
    (highPrefix h S).card=Fintype.card (BaseLabel (phi S)) := by simpa [highPrefix] using Fintype.card_congr (prefixEquiv h (phi S))

theorem abs_high (h : normalizedCounting) (p : Bool×ℕ) :
    |fullSignedHeight h (.inr p)|=(occurrenceOrder h p.2).height := by
  have hp := (occurrenceOrder h p.2).property.1
  rcases p with ⟨b,i⟩
  cases b <;> simp [fullSignedHeight,abs_of_nonneg (show 0≤(occurrenceOrder h i).height by exact le_trans zero_le_one hp.le)]

theorem height_interval {u s : ℝ} (hs : s∈Icc u (u+1)) :
    |u|-1≤|s| ∧ |s|≤|u|+1 := by
  have he : |s-u|≤1 := abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have H := abs_abs_sub_abs_le_abs_sub s u
  obtain ⟨ha,hb⟩ := abs_le.mp (H.trans he)
  constructor <;> linarith

def physicalClosedCell (h : normalizedCounting) (u : ℝ) : Finset FullSigned :=
  ((univ : Finset LowSigned).disjSum ((univ : Finset Bool) ×ˢ highPrefix h (|u|+1))).filter
    (fun p => fullSignedHeight h p∈Icc u (u+1))

@[simp] theorem mem_physicalClosedCell (h : normalizedCounting) (u : ℝ) (p : FullSigned) :
    p∈physicalClosedCell h u ↔ fullSignedHeight h p∈Icc u (u+1) := by
  rw [physicalClosedCell,Finset.mem_filter]
  refine and_iff_right_of_imp ?_
  intro hp
  cases p with
  | inl p => simp
  | inr p =>
    simp only [Finset.inr_mem_disjSum,Finset.mem_product,Finset.mem_univ,true_and]
    apply (mem_highPrefix h (by linarith [abs_nonneg u])).2
    simpa only [←abs_high h p] using (height_interval hp).2

/-- Actual scaled counts at interval index j for scale at least one. -/
def scaledPhysicalCell (h : normalizedCounting) (a s : ℝ) (j : ℤ) : Finset FullSigned :=
  (physicalClosedCell h (s+(j:ℝ)/a)).filter
    (fun p => a*(fullSignedHeight h p-s)∈Ico (j:ℝ) (j+1))

@[simp] theorem mem_scaledPhysicalCell (h : normalizedCounting) {a : ℝ} (ha : 1≤a) (s : ℝ) (j : ℤ) (p : FullSigned) :
    p∈scaledPhysicalCell h a s j ↔ a*(fullSignedHeight h p-s)∈Ico (j:ℝ) (j+1) := by
  rw [scaledPhysicalCell,Finset.mem_filter,mem_physicalClosedCell]
  apply and_iff_right_of_imp
  intro hp
  have hpos : 0<a := by linarith
  have h₁ := (div_le_iff₀ hpos).2 (by simpa [mul_comm] using hp.1)
  have h₂ := (lt_div_iff₀ hpos).2 (by simpa [mul_comm] using hp.2)
  rw [add_div] at h₂
  have hb : 1/a≤1 := (div_le_one hpos).mpr ha
  exact ⟨by linarith,by linarith⟩

def countedAtHeight (T : ℝ) : ℝ :=
  (Fintype.card (BaseLabel (phi T)):ℝ) + (lowPrefix T).card

end Work2.Arithmetic
