module
public import Work2.W13SinePermutation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
@[expose] public section
noncomputable section
open Finset
namespace Work2.Arithmetic
variable {A : Type*} [DecidableEq A]

/-- Orders of distinct labels. The labels may have coincident frequencies. -/
def labelOrders (s : Finset A) := s.toList.permutations.toFinset

theorem mem_labelOrders {s : Finset A} {p : List A} :
    p ∈ labelOrders s ↔ p.Nodup ∧ p.toFinset = s := by
  rw [labelOrders,List.mem_toFinset,List.mem_permutations]
  constructor
  · intro hp
    refine ⟨hp.nodup_iff.mpr s.nodup_toList,?_⟩
    ext a
    rw [List.mem_toFinset,hp.mem_iff,mem_toList]
  · rintro ⟨hn,hs⟩
    apply (List.perm_ext_iff_of_nodup hn s.nodup_toList).mpr
    intro a
    rw [mem_toList,←hs,List.mem_toFinset]

theorem card_labelOrders (s : Finset A) : (labelOrders s).card=s.card.factorial := by
  rw [labelOrders,List.toFinset_card_of_nodup (List.nodup_permutations _ s.nodup_toList),
    List.length_permutations,length_toList]

theorem labelOrders_length {s : Finset A} {p : List A} (h : p ∈ labelOrders s) :
    p.length=s.card := by
  obtain ⟨hn,rfl⟩ := mem_labelOrders.mp h
  exact (List.toFinset_card_of_nodup hn).symm

theorem labelOrders_cut {s : Finset A} {p : List A} (h : p ∈ labelOrders s) (k : ℕ) :
    p.take k ∈ labelOrders (p.take k).toFinset ∧
    p.drop k ∈ labelOrders (s \ (p.take k).toFinset) := by
  have hn := (mem_labelOrders.mp h).1
  have hs := (mem_labelOrders.mp h).2
  rw [←List.take_append_drop k p,List.nodup_append] at hn
  rw [←List.take_append_drop k p,List.toFinset_append] at hs
  refine ⟨mem_labelOrders.mpr ⟨hn.1,rfl⟩,mem_labelOrders.mpr ⟨hn.2.1,?_⟩⟩
  rw [←hs]
  ext a
  simp only [mem_sdiff,mem_union,List.mem_toFinset]
  exact ⟨fun ha => ⟨Or.inr ha,fun he => hn.2.2 a he a ha rfl⟩,fun he => he.1.resolve_left he.2⟩

theorem card_prefix_orders {s t : Finset A} (ht : t⊆s) :
    ((labelOrders s).filter (fun p=> (p.take t.card).toFinset=t)).card =
      t.card.factorial*(s \ t).card.factorial := by
  rw [←card_labelOrders t,←card_labelOrders (s \ t),←card_product]
  apply card_nbij' (fun p => (p.take t.card,p.drop t.card)) (fun q => q.1 ++ q.2)
  · intro p hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    have hh := labelOrders_cut hm t.card
    rw [he] at hh
    exact mem_product.mpr hh
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    have hl : a.length=t.card := labelOrders_length ha
    obtain ⟨hna,hea⟩ := mem_labelOrders.mp ha
    obtain ⟨hnb,heb⟩ := mem_labelOrders.mp hb
    change a.toFinset = t at hea
    change b.toFinset = s \ t at heb
    change a.Nodup at hna
    change b.Nodup at hnb
    refine mem_filter.mpr ⟨mem_labelOrders.mpr ⟨List.nodup_append.mpr ⟨hna,hnb,?_⟩,?_⟩,?_⟩
    · intro i hi j hj e
      subst j
      exact (mem_sdiff.mp (heb ▸ List.mem_toFinset.mpr hj : i ∈ s \ t)).2
        (hea ▸ List.mem_toFinset.mpr hi)
    · simp only [List.toFinset_append,hea,heb,union_sdiff_of_subset ht]
    · simp only [←hl,List.take_left,hea]
  · intro p _
    exact List.take_append_drop _ _
  · rintro ⟨a,b⟩ h
    have hl : a.length=t.card := labelOrders_length (mem_product.mp h).1
    simp only [←hl,List.take_left,List.drop_left]

#print axioms card_prefix_orders
end Work2.Arithmetic
