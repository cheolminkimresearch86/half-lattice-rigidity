module

public import Work2.W12SignedComplete
public import Work2.ZetaOccurrences
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Logic.Equiv.Sum

@[expose] public section

/-! Reindex the manuscript low labels and any enumeration of its exact high multiplicity labels. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
namespace Work2.Arithmetic.Weil.Native

abbrev LowerSite := {t : ℝ // 0<t ∧ t≤1 ∧ riemannZeta (line t)=0}
abbrev LowerOccurrence := Σ t : LowerSite, Fin (multiplicity t.val)
abbrev UpperOccurrence := {a : ℝ ×ₗ ℕ // 1 < (ofLex a).1 ∧ (ofLex a).2 < multiplicity (ofLex a).1}
abbrev PosPair := {u : ℝ × ℕ // 0<u.1 ∧ u.2<multiplicity u.1}
def posEncode (h : ℕ ≃ UpperOccurrence) : LowerOccurrence ⊕ ℕ → PosPair
  | .inl a => ⟨(a.1.val,a.2.val),a.1.property.1,a.2.isLt⟩
  | .inr i => ⟨ofLex (h i).val,zero_lt_one.trans (h i).property.1,
    (h i).property.2⟩

def posDecode (h : ℕ ≃ UpperOccurrence) (u : PosPair) : LowerOccurrence ⊕ ℕ :=
  if hl : u.val.1≤1 then .inl ⟨⟨u.val.1,u.property.1,hl,
    (multiplicity_pos_iff _).mp (Nat.zero_le u.val.2 |>.trans_lt u.property.2)⟩,
    ⟨u.val.2,u.property.2⟩⟩
  else .inr ((h).symm ⟨toLex u.val,lt_of_not_ge hl,u.property.2⟩)

def posEquiv (h : ℕ ≃ UpperOccurrence) : LowerOccurrence ⊕ ℕ ≃ PosPair where
  toFun := posEncode h
  invFun := posDecode h
  left_inv := by
    rintro (⟨t,k⟩|i)
    · simp [posDecode,posEncode,t.property.2.1]
    · simp only [posDecode,posEncode]
      split
      · rename_i hl
        exact False.elim ((not_le_of_gt (h i).property.1) hl)
      · exact congrArg Sum.inr (h.symm_apply_apply i)
  right_inv u := by
    unfold posDecode
    split
    · rfl
    · apply Subtype.ext
      simp [posEncode]


def posZero (u : PosPair) : StripZero :=
  ⟨line u.val.1,(multiplicity_pos_iff _).mp ((Nat.zero_le _).trans_lt u.property.2),
    by norm_num, by norm_num⟩

theorem pos_line (rh : RiemannHypothesis) (p : PositiveZetaLab) :
    p.val.1.val=line p.val.1.val.im :=
  positive_zero_on_line rh p.val.1.property.1 p.property

def positiveEquiv (rh : RiemannHypothesis) : PosPair ≃ PositiveZetaLab where
  toFun u := ⟨⟨posZero u,⟨u.val.2,u.property.2⟩⟩,by simpa [zetaHeight,posZero] using u.property.1⟩
  invFun p := ⟨(p.val.1.val.im,p.val.2.val),p.property, by
    have hp := p.val.2.isLt
    change p.val.2.val < (analyticOrderAt riemannZeta p.val.1.val).toNat at hp
    change p.val.2.val < (analyticOrderAt riemannZeta (line p.val.1.val.im)).toNat
    simpa only [←pos_line rh p] using hp⟩
  left_inv u := by apply Subtype.ext; simp [posZero]
  right_inv p := by
    apply Subtype.ext
    have hz : posZero ⟨(p.val.1.val.im,p.val.2.val),p.property, by
      simpa only [multiplicity,Zeta23.zeroMult,←pos_line rh p] using p.val.2.isLt⟩ = p.val.1 :=
      Subtype.ext (pos_line rh p).symm
    exact Sigma.ext hz ((Fin.heq_ext_iff (congrArg (fun z : StripZero => Zeta23.zeroMult z) hz)).mpr rfl)

abbrev IndexedSigned := (Bool × LowerOccurrence) ⊕ (Bool × ℕ)

def indexedEquiv (h : ℕ ≃ UpperOccurrence) (rh : RiemannHypothesis) :
    IndexedSigned ≃ Σ z : Zeta23.zetaZeroConfig.carrier, Fin (Zeta23.zetaZeroConfig.mult z) :=
  (Equiv.prodSumDistrib Bool LowerOccurrence ℕ).symm |>.trans
    ((Equiv.prodCongr (Equiv.refl _) ((posEquiv h).trans (positiveEquiv rh))).trans (signedPhysicalEquiv rh))

def indexedHeight (h : ℕ ≃ UpperOccurrence) : IndexedSigned → ℝ :=
  Sum.elim (fun p => if p.1 then p.2.1.val else -p.2.1.val)
    (fun p => if p.1 then (ofLex (h p.2).val).1 else -(ofLex (h p.2).val).1)

theorem indexedEquiv_height (h : ℕ ≃ UpperOccurrence) (rh : RiemannHypothesis) (p : IndexedSigned) :
    (indexedEquiv h rh p).1.val.im = indexedHeight h p := by
  unfold indexedEquiv
  rw [Equiv.trans_apply, Equiv.trans_apply,signedPhysicalEquiv_height]
  rcases p with ⟨b,a⟩|⟨b,i⟩ <;> cases b <;> simp [indexedHeight,zetaHeight,positiveEquiv,posZero,posEquiv,posEncode]

#print axioms indexedEquiv
#print axioms indexedEquiv_height
end Work2.Arithmetic.Weil.Native
