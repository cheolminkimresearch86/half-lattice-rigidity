module

public import Work2.EndpointCounts
public import Work2.W10ZetaOrder

@[expose] public section

/-! Periodic reduced gap masses evaluated as three finite ordinary label counts.
The base-cell indexing may be any bijection with a finite set of labels. -/
noncomputable section
open Finset Set MeasureTheory Classical
open scoped ENNReal
namespace Work2.Periodization

theorem sharp_card_sum {ι : Type*} [DecidableEq ι] (I J : Finset ι) (y : ι→ℝ)
    (s : Set ℝ) (r : ℝ) (same : Bool) :
    (sharpPairs I J y s r same).card =
    ∑ i ∈ I,(J.filter (fun j => (same=false ∨ i≠j) ∧ y j-y i+r ∈ s)).card := by
  classical
  unfold sharpPairs
  rw [← Finset.card_sigma]
  apply Finset.card_bij (fun p _ => ⟨p.1,p.2⟩)
  · intro p hp
    obtain ⟨hp,hg⟩ := Finset.mem_filter.mp hp
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hp
    exact Finset.mem_sigma.mpr ⟨hi,Finset.mem_filter.mpr ⟨hj,hg⟩⟩
  · rintro ⟨i,j⟩ hi ⟨i',j'⟩ hi' he
    simpa using he
  · rintro ⟨i,j⟩ hp
    obtain ⟨hi,hp⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hj,hg⟩ := Finset.mem_filter.mp hp
    exact ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,hg⟩,rfl⟩

def threeShifts : Finset ℤ := {0,1,-1}

def countAt {ι : Type*} [DecidableEq ι] (I : Finset ι) (y : ι→ℝ) (V : ℝ) (s : Set ℝ) (k : ℤ) :=
  (sharpPairs I I y s ((k:ℝ)*V) (decide (k=0))).card

theorem baseGapMass_finite {N : ℕ} (V M : ℝ) (y : Fin N→ℝ) (s : Set ℝ)
    (hy : ∀ i, y i ∈ Ioc 0 V) (hs : ∀ u∈s, |u|≤M) (hM : 0≤M) (hV : 2*M<V) :
    baseGapMass V y s = ↑(∑ k ∈ threeShifts,countAt Finset.univ y V s k) := by
  classical
  let w (i j : Fin N) (k : ℤ) : ℝ≥0∞ :=
    if (k≠0 ∨ i≠j) ∧ y j-y i+(k:ℝ)*V∈s then 1 else 0
  have hsum (i : Fin N) :
      (∑' p : Partner i,s.indicator (fun _ => (1:ℝ≥0∞)) (baseGap V y i p)) =
      ∑ j : Fin N, ∑ k ∈ threeShifts,w i j k := by
    let f (p : Fin N×ℤ) := s.indicator (fun _ => (1:ℝ≥0∞)) (y p.1-y i+(p.2:ℝ)*V)
    change (∑' p : ↥{q : Fin N×ℤ | q≠(i,0)}, f p.val) = _
    rw [tsum_subtype {q : Fin N×ℤ | q≠(i,0)} f, ENNReal.tsum_prod',tsum_fintype]
    apply Finset.sum_congr rfl
    intro j hj
    have hw (k : ℤ) : ({q : Fin N×ℤ | q≠(i,0)}.indicator f (j,k)) = w i j k := by
      dsimp [Set.indicator,f,w]
      by_cases h0 : k=0 <;> by_cases hij : i=j <;> simp_all [eq_comm]
    simp_rw [hw]
    apply tsum_eq_sum
    intro k hk
    have hk' : k≠0 := by intro e;subst k;simp [threeShifts] at hk
    apply if_neg
    rintro ⟨_,hgap⟩
    have hh := wrap_localization (hy i) (hy j) hM hV hk' (hs _ hgap)
    rcases hh with hh|hh <;> simp [threeShifts,hh.1] at hk
  rw [baseGapMass,tsum_fintype]
  simp_rw [hsum,Finset.sum_comm (s:=Finset.univ (α:=Fin N)) (t:=threeShifts)]
  push_cast
  apply Finset.sum_congr rfl
  intro k hk
  rw [countAt,sharp_card_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro j hj
  simp [w,decide_eq_false_iff_not]

theorem countAt_equiv {ι : Type*} [DecidableEq ι] {N : ℕ} (I : Finset ι)
    (e : Fin N ≃ ↥I) (y : ι→ℝ) (V : ℝ) (s : Set ℝ) (k : ℤ) :
    countAt Finset.univ (fun i => y (e i).val) V s k = countAt I y V s k := by
  classical
  unfold countAt sharpPairs
  apply Finset.card_bij (fun p _ => ((e p.1).val,(e p.2).val))
  · rintro ⟨i,j⟩ hp
    obtain ⟨_,hd,hg⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(e i).property,(e j).property⟩,
      hd.imp_right (fun h h' => h (e.injective (Subtype.ext h'))),hg⟩
  · rintro ⟨i,j⟩ hi ⟨a,b⟩ hj he
    exact Prod.ext (e.injective (Subtype.ext (congrArg Prod.fst he))) (e.injective (Subtype.ext (congrArg Prod.snd he)))
  · rintro ⟨i,j⟩ hp
    obtain ⟨hIJ,hd,hg⟩ := Finset.mem_filter.mp hp
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hIJ
    refine ⟨(e.symm ⟨i,hi⟩,e.symm ⟨j,hj⟩),?_,by simp⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩,?_,?_⟩
    · apply hd.imp_right
      intro hn he
      exact hn (congrArg (fun z : ↥I => z.val) (e.symm.injective he))
    · simpa using hg

end Work2.Periodization
