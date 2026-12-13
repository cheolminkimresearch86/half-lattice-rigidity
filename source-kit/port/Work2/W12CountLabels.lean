module

public import Work2.ArithmeticCountBase
public import Mathlib.Algebra.BigOperators.Finprod

@[expose] public section

/-! Over the frozen Mathlib, read the upstream count literally as an open-strip,
multiplicity-weighted finite sum on the half-open physical-height window.
The analytic order can be taken on the open left half-plane containing the strip. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Filter Finset Classical
open scoped Topology
namespace Work2.Arithmetic
open W10
namespace CountBridge

def stripWindow (a b : ℝ) := {z : ℂ | riemannZeta z=0 ∧ 0<z.re ∧ z.re<1 ∧ z.im∈Ioc a b}
def stripMult (z : ℂ) : ℕ := (analyticOrderAt riemannZeta z).toNat
def stripCount (a b : ℝ) : ℕ := ∑ᶠ z∈stripWindow a b,stripMult z
def posSites (a b : ℝ) := {t : ℝ | t∈Ioc a b ∧ riemannZeta (line t)=0}

theorem posFinite (a b : ℝ) : (posSites a b).Finite :=
  (finite_line_zeros a b).subset (fun _ h => ⟨⟨h.1.1.le,h.1.2⟩,h.2⟩)

@[simp] theorem stripMult_line (t : ℝ) : stripMult (line t)=multiplicity t := by
  rfl

theorem window_eq_image (rh : RiemannHypothesis) {a b : ℝ} (ha : 0≤a) :
    stripWindow a b = line '' posSites a b := by
  ext z
  constructor
  · intro hz
    have e := positive_zero_on_line rh hz.1 (ha.trans_lt hz.2.2.2.1)
    exact ⟨z.im,⟨hz.2.2.2,(congrArg riemannZeta e).symm.trans hz.1⟩,e.symm⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨ht.2,by rw [line_re];norm_num,by rw [line_re];norm_num,by simpa only [line_im] using ht.1⟩

theorem stripCount_sum (rh : RiemannHypothesis) {a b : ℝ} (ha : 0≤a) :
    stripCount a b=∑ t∈(posFinite a b).toFinset,multiplicity t := by
  let S := (posFinite a b).toFinset
  let F := S.map ⟨line,line_injective⟩
  have he : (F:Set ℂ)=stripWindow a b := by
    rw [window_eq_image rh ha]
    simp [F,S,Finset.coe_map]
  unfold stripCount
  rw [finsum_mem_eq_sum_of_subset _ (t:=F) (by rw [he];exact Set.inter_subset_left) he.subset]
  simp [F,S,Finset.sum_map]

private theorem base_sites_eq {T : ℝ} (hT : 1≤T) : baseSites (phi T)=posSites 1 T := by
  ext t
  constructor
  · rintro ⟨hp,hy,hz⟩
    have ht : 1<t := by
      by_contra! hn
      exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hp.le (Real.log_nonpos hp.le hn)) (by positivity))) hy.1
    exact ⟨⟨ht,(phi_strict.le_iff_le ht.le hT).mp hy.2⟩,hz⟩
  · rintro ⟨⟨h,h'⟩,hz⟩
    have hp : 0<t := zero_lt_one.trans h
    exact ⟨hp,⟨div_pos (mul_pos hp (Real.log_pos h)) (by positivity),phi_strict.monotoneOn h.le hT h'⟩,hz⟩

theorem base_card_as_strip (rh : RiemannHypothesis) {T : ℝ} (hT : 1≤T) :
    Fintype.card (BaseLabel (phi T))=stripCount 1 T := by
  classical
  rw [stripCount_sum rh (by norm_num)]
  let S := (posFinite 1 T).toFinset
  have he : (↑S:Set ℝ)=baseSites (phi T) := by rw [base_sites_eq hT];simp [S]
  let e : baseSites (phi T) ≃ S := Equiv.subtypeEquivRight (fun t => by
    change t∈baseSites (phi T) ↔ t∈(↑S:Set ℝ)
    rw [he])
  let E : BaseLabel (phi T) ≃ (Σ t:S, Fin (multiplicity t.1)) :=
    Equiv.sigmaCongr e (fun _ => Equiv.refl _)
  rw [Fintype.card_congr E,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Finset.sum_attach _ _

theorem stripCount_add (rh : RiemannHypothesis) {a b c : ℝ} (ha : 0≤a) (hab : a≤b) (hbc : b≤c) :
    stripCount a b+stripCount b c=stripCount a c := by
  rw [stripCount_sum rh ha,stripCount_sum rh (ha.trans hab),stripCount_sum rh ha]
  have hd : Disjoint (posFinite a b).toFinset (posFinite b c).toFinset := by
    apply Finset.disjoint_left.mpr
    intro t ht hb
    rw [Set.Finite.mem_toFinset] at ht hb
    exact (not_lt_of_ge ht.1.2) hb.1.1
  rw [←Finset.sum_union hd]
  congr 1
  ext t
  simp only [Finset.mem_union,Set.Finite.mem_toFinset,posSites,Set.mem_setOf_eq,Set.mem_Ioc]
  constructor
  · rintro (⟨⟨ht,ht'⟩,hz⟩|⟨⟨ht,ht'⟩,hz⟩)
    · exact ⟨⟨ht,ht'.trans hbc⟩,hz⟩
    · exact ⟨⟨hab.trans_lt ht,ht'⟩,hz⟩
  · rintro ⟨⟨ht,ht'⟩,hz⟩
    rcases le_or_gt t b with H|H
    · exact Or.inl ⟨⟨ht,H⟩,hz⟩
    · exact Or.inr ⟨⟨H,ht'⟩,hz⟩

theorem stripCount_mono (rh : RiemannHypothesis) {a b c d : ℝ} (ha : 0≤a) (hac : a≤c) (hdb : d≤b) :
    stripCount c d≤stripCount a b := by
  rw [stripCount_sum rh (ha.trans hac),stripCount_sum rh ha]
  apply Finset.sum_le_sum_of_subset
  intro t ht
  rw [Set.Finite.mem_toFinset] at ht ⊢
  exact ⟨⟨hac.trans_lt ht.1.1,ht.1.2.trans hdb⟩,ht.2⟩

#print axioms base_card_as_strip
#print axioms stripCount_add
end CountBridge
end Work2.Arithmetic
