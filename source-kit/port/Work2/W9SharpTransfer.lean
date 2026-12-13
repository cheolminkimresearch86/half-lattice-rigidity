module

public import Work2.W9PeriodSharp
public import Work2.PeriodicZeta
public import Work2.W10Gaps
public import Work2.W9SignedWindows

@[expose] public section

/-! Actual periodic zeta pair measure versus unfolded positive-partner counts. -/
noncomputable section
open Finset Set MeasureTheory Classical Filter
open scoped ENNReal Topology
namespace Work2.W10.Ordinates
open Work2.Periodization

def trueCount (Y : Ordinates) (V M : ℝ) (s : Set ℝ) :=
  (sharpPairs (Y.prefixSites V) (Y.prefixSites (V+M)) Y.y s 0 true).card

def periodicCount (Y : Ordinates) (V : ℝ) (s : Set ℝ) :=
  ∑ k ∈ threeShifts,countAt (Y.prefixSites V) Y.y V s k

private theorem lower_strip (Y : Ordinates) (I : Finset ℕ) (a b : ℝ) :
    (strip I Y.y a b).card ≤ (Y.signedClosed a b).card := by
  apply Finset.card_le_card_of_injOn (fun i => (true,i))
  · intro i hi
    exact (Y.mem_signedClosed _ _ _).mpr (Finset.mem_filter.mp hi).2
  · intro i _ j _ h
    exact congrArg Prod.snd h

theorem true_eq (Y : Ordinates) (V M : ℝ) (hM : 0≤M) (s : Set ℝ) :
    Y.trueCount V M s = countAt (Y.prefixSites V) Y.y V s 0 +
     (sharpPairs (Y.prefixSites V) (Y.prefixSites (V+M) \ Y.prefixSites V) Y.y s 0 true).card := by
  let I := Y.prefixSites V
  let J := Y.prefixSites (V+M)
  have hs : I⊆J := by intro i hi;exact (Y.mem_prefix _ _).mpr (by linarith [(Y.mem_prefix _ _).mp hi])
  have hU : sharpPairs I J Y.y s 0 true =
      sharpPairs I I Y.y s 0 true ∪ sharpPairs I (J\I) Y.y s 0 true := by
    ext ⟨i,j⟩
    have hp (A B : Finset ℕ) : (i,j) ∈ A.product B ↔ i∈A ∧ j∈B := Finset.mem_product
    simp only [sharpPairs,Finset.mem_filter,hp,Finset.mem_union,Finset.mem_sdiff]
    by_cases h : j∈I
    · exact ⟨fun hp => Or.inl ⟨⟨hp.1.1,h⟩,hp.2⟩,fun hp => hp.elim
        (fun hh => ⟨⟨hh.1.1,hs h⟩,hh.2⟩) (fun hh => ⟨⟨hh.1.1,hh.1.2.1⟩,hh.2⟩)⟩
    · tauto
  have hd : Disjoint (sharpPairs I I Y.y s 0 true) (sharpPairs I (J\I) Y.y s 0 true) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2).2
      (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
  unfold trueCount
  rw [hU,Finset.card_union_of_disjoint hd]
  simp [countAt,I,J]

theorem finite_endpoint (Y : Ordinates) (M V : ℝ) (s : Set ℝ) (hM : 0≤M) (hV : 2*M<V)
    (hs : ∀ u∈s, |u|≤M) :
    |(Y.periodicCount V s:ℝ)-Y.trueCount V M s| ≤
      ((Y.signedClosed (V-M) V).card:ℝ) *
        (2*(Y.signedClosed 0 M).card + (Y.signedClosed V (V+M)).card) := by
  let I := Y.prefixSites V
  let J := Y.prefixSites (V+M) \ I
  let E := (sharpPairs I J Y.y s 0 true).card
  let B := (Y.signedClosed (V-M) V).card
  let L := (Y.signedClosed 0 M).card
  let R := (Y.signedClosed V (V+M)).card
  have hI i (hi : i∈I) : Y.y i∈Ioc 0 V := ⟨Y.positive i,(Y.mem_prefix _ _).mp hi⟩
  have hJ j (hj : j∈J) : V<Y.y j := lt_of_not_ge (fun h => (Finset.mem_sdiff.mp hj).2 ((Y.mem_prefix _ _).mpr h))
  have he : E≤B*R := (missing_count I J Y.y (fun i hi => (hI i hi).2) hJ hs).trans
    (Nat.mul_le_mul (Y.lower_strip _ _ _) (Y.lower_strip _ _ _))
  have hw (k : ℤ) (hk : k≠0) : countAt I Y.y V s k ≤ B*L := by
    unfold countAt
    simp only [decide_eq_false hk]
    exact (wrap_count Y.y hI hs hM hV hk).trans (Nat.mul_le_mul (Y.lower_strip _ _ _) (Y.lower_strip _ _ _))
  have hp : Y.periodicCount V s = countAt I Y.y V s 0 + countAt I Y.y V s 1 + countAt I Y.y V s (-1) := by
    simp [periodicCount,threeShifts,I,add_assoc]
  have ht := Y.true_eq V M hM s
  change Y.trueCount V M s = countAt I Y.y V s 0 + E at ht
  rw [hp,ht]
  push_cast
  have hE : (E:ℝ) ≤ (B:ℝ)*R := by exact_mod_cast he
  have hW1 : (countAt I Y.y V s 1:ℝ) ≤ (B:ℝ)*L := by exact_mod_cast hw 1 (by norm_num)
  have hW2 : (countAt I Y.y V s (-1):ℝ) ≤ (B:ℝ)*L := by exact_mod_cast hw (-1) (by norm_num)
  change |_-_| ≤ (B:ℝ)*(2*(L:ℝ)+R)
  apply abs_le.mpr
  constructor <;> nlinarith [Nat.cast_nonneg (α:=ℝ) E,Nat.cast_nonneg (α:=ℝ) (countAt I Y.y V s 1),
    Nat.cast_nonneg (α:=ℝ) (countAt I Y.y V s (-1)),mul_nonneg (Nat.cast_nonneg (α:=ℝ) B) (Nat.cast_nonneg (α:=ℝ) L),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) B) (Nat.cast_nonneg (α:=ℝ) R)]

theorem shortCount_eq_true (Y : Ordinates) (V d : ℝ) :
    Y.shortCount d V = Y.trueCount V d (Icc (-d) d) := by
  unfold trueCount shortCount
  rw [sharp_card_sum]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  ext j
  simp only [mem_neighbors,Finset.mem_filter,mem_prefix,add_zero,Set.mem_Icc,Bool.true_eq_false,false_or,abs_le]
  constructor
  · rintro ⟨hn,hl,hh⟩
    exact ⟨by linarith [(Y.mem_prefix _ _).mp hi],hn,hl,hh⟩
  · tauto

def defectSet (M δ : ℝ) := {x : ℝ | |x|≤M ∧ δ≤halfDist x}

theorem defectCount_eq_true (Y : Ordinates) (V M δ : ℝ) :
    Y.defectCount M δ V = Y.trueCount V M (defectSet M δ) := by
  unfold trueCount defectCount
  rw [sharp_card_sum]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  ext j
  simp only [defectPartners,Finset.mem_filter,mem_neighbors,mem_prefix,Bool.true_eq_false,false_or,
    add_zero,defectSet,Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨hn,hh⟩,hd⟩
    exact ⟨by linarith [(Y.mem_prefix _ _).mp hi,(abs_le.mp hh).2],hn,hh,hd⟩
  · tauto

end Work2.W10.Ordinates
namespace Work2.Arithmetic
open Work2.W10 Work2.Model Work2.Periodization

theorem periodic_reduced_eq (h : normalizedCounting) (V M : ℝ) (s : Set ℝ) (hs : MeasurableSet s)
    (hM : 0≤M) (hV : 2*M<V) (hgap : ∀ u∈s,|u|≤M) :
    (factorialPairReduced Suspension.phaseLaw (periodicZeta V (by linarith))).real s =
      ((ordinates h).periodicCount V s:ℝ)/V := by
  let e : Fin (Fintype.card (BaseLabel V)) ≃ ↥((ordinates h).prefixSites V) :=
    (Fintype.equivFin _).symm.trans (prefixEquiv h V).symm
  have he (i) : baseLocations V i=(ordinates h).y (e i).val := by
    have hh := (prefixEquiv h V).apply_symm_apply ((Fintype.equivFin _).symm i)
    exact (congrArg (fun b : BaseLabel V => unfolded b.1.val) hh).symm
  have hh := reduced_period V (by linarith : 0<V) (baseLocations V) s hs
  rw [baseGapMass_finite V M (baseLocations V) s (baseLocation_mem V) hgap hM hV] at hh
  simp_rw [funext he, countAt_equiv ((ordinates h).prefixSites V) e (ordinates h).y V s] at hh
  have hreal := congrArg ENNReal.toReal hh
  simp only [ENNReal.toReal_ofReal_mul _ _ (show 0≤V by linarith),ENNReal.toReal_natCast] at hreal
  apply (eq_div_iff (show V≠0 by linarith)).mpr
  rw [mul_comm]
  rw [←funext he] at hreal
  exact hreal

#print axioms periodic_reduced_eq
#print axioms W10.Ordinates.finite_endpoint
end Work2.Arithmetic
