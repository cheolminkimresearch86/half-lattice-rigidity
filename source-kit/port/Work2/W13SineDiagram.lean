module
public import Work2.PrimePartition
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Sign
@[expose] public section

/-! A diagram records an occurrence partition and a permutation of its
blocks. The connected components correspond to the orbits of this permutation,
including singleton orbits. The constructions work on labels of arbitrary type. -/
noncomputable section
open Equiv Finset Classical
namespace Work2.Arithmetic

abbrev SineDiagram (A : Type*) := (s : Setoid A) × Perm (Quotient s)
abbrev SineSingle (A : Type*) :=
  (s : Setoid A) × {σ : Perm (Quotient s) // σ.IsCycleOn Set.univ}
abbrev SineFiber {A : Type*} (r : Setoid A) (c : Quotient r) :=
  {i : A // Quotient.mk r i = c}
abbrev SineFamily {A : Type*} (r : Setoid A) :=
  ∀ c : Quotient r, SineSingle (SineFiber r c)

variable {A B : Type*}

def sineForget (u : SineSingle A) : SineDiagram A := ⟨u.1,u.2.val⟩

theorem sineForget_injective : Function.Injective (sineForget (A := A)) := by
  rintro ⟨s,⟨σ,hσ⟩⟩ ⟨t,⟨τ,hτ⟩⟩ h
  change (⟨s,σ⟩ : SineDiagram A) = ⟨t,τ⟩ at h
  cases h
  rfl

def sineStep (d : SineDiagram A) (i j : A) : Prop :=
  d.2 (Quotient.mk d.1 i) = Quotient.mk d.1 j

def sineCoarse (d : SineDiagram A) : Setoid A :=
  Setoid.comap (Quotient.mk d.1) (Perm.SameCycle.setoid d.2)

theorem sineStep_same {d : SineDiagram A} {i j : A} (h : sineStep d i j) :
    Quotient.mk (sineCoarse d) i = Quotient.mk (sineCoarse d) j :=
  Quotient.sound (show d.2.SameCycle (Quotient.mk d.1 i) (Quotient.mk d.1 j) from
    ⟨1, by rw [zpow_one]; exact h⟩)

private theorem sineStep_ker (d : SineDiagram A) (i j : A) :
    d.1.r i j ↔ ∀ k, sineStep d i k ↔ sineStep d j k := by
  rw [← Quotient.eq]
  constructor
  · intro h k
    unfold sineStep
    rw [h]
  · intro h
    obtain ⟨k,hk⟩ := Quotient.exists_rep (d.2 (Quotient.mk d.1 i))
    apply d.2.injective
    exact hk.symm.trans ((h k).mp hk.symm).symm

theorem sineDiagram_ext {d e : SineDiagram A} (h : ∀ i j, sineStep d i j ↔ sineStep e i j) :
    d = e := by
  have hh : d.1 = e.1 := by
    apply Setoid.ext
    intro i j
    rw [sineStep_ker, sineStep_ker]
    simp_rw [h]
  rcases d with ⟨s,σ⟩
  rcases e with ⟨t,τ⟩
  change s = t at hh
  subst t
  suffices σ = τ by subst τ; rfl
  ext c
  refine Quotient.inductionOn c ?_
  intro i
  obtain ⟨j,hj⟩ := Quotient.exists_rep (σ (Quotient.mk s i))
  exact hj.symm.trans ((h i j).mp hj.symm).symm

/-- Transport an arbitrary permutation to the canonical quotient labels. -/
def sineFromLabels (g : A → B) (hg : Function.Surjective g) (σ : Perm B) : SineDiagram A :=
  ⟨Setoid.ker g, (Setoid.quotientKerEquivOfSurjective g hg).symm.permCongr σ⟩

theorem sineStep_fromLabels (g : A → B) (hg : Function.Surjective g) (σ : Perm B) (i j : A) :
    sineStep (sineFromLabels g hg σ) i j ↔ σ (g i) = g j := by
  let e := Setoid.quotientKerEquivOfSurjective g hg
  change e.symm (σ (g i)) = Quotient.mk (Setoid.ker g) j ↔ _
  exact e.symm_apply_eq

theorem sineSame_fromLabels (g : A → B) (hg : Function.Surjective g) (σ : Perm B) (i j : A) :
    (sineCoarse (sineFromLabels g hg σ)).r i j ↔ σ.SameCycle (g i) (g j) := by
  let e := Setoid.quotientKerEquivOfSurjective g hg
  change (e.symm.permCongrHom σ).SameCycle (Quotient.mk _ i) (Quotient.mk _ j) ↔ _
  apply exists_congr
  intro n
  rw [← map_zpow]
  exact sineStep_fromLabels g hg (σ^n) i j

def sineSingleFromLabels (g : A → B) (hg : Function.Surjective g) (σ : Perm B)
    (hσ : σ.IsCycleOn Set.univ) : SineSingle A :=
  let d := sineFromLabels g hg σ
  ⟨d.1,d.2,d.2.bijective.bijOn_univ,by
    intro x _ y _
    obtain ⟨i,rfl⟩ := Quotient.exists_rep x
    obtain ⟨j,rfl⟩ := Quotient.exists_rep y
    exact (sineSame_fromLabels g hg σ i j).mpr (hσ.2 (Set.mem_univ _) (Set.mem_univ _))⟩

/-- The coarse component of any fine block of the diagram. -/
def sineComponent (d : SineDiagram A) : Quotient d.1 → Quotient (sineCoarse d) :=
  Quotient.lift (Quotient.mk (sineCoarse d))
    (fun _ _ h => Quotient.sound ((Quotient.sound h).sameCycle d.2))

theorem sineComponent_eq (d : SineDiagram A) (a b : Quotient d.1) :
    sineComponent d a = sineComponent d b ↔ d.2.SameCycle a b := by
  refine Quotient.inductionOn₂ a b ?_
  intro i j
  exact Quotient.eq

def sineSliceMap (d : SineDiagram A) (c : Quotient (sineCoarse d)) :
    SineFiber (sineCoarse d) c → {a : Quotient d.1 // sineComponent d a = c} :=
  fun i => ⟨Quotient.mk d.1 i.val,i.property⟩

theorem sineSliceMap_surjective (d : SineDiagram A) (c : Quotient (sineCoarse d)) :
    Function.Surjective (sineSliceMap d c) := by
  rintro ⟨a,ha⟩
  obtain ⟨i,rfl⟩ := Quotient.exists_rep a
  exact ⟨⟨i,ha⟩,rfl⟩

def sineSlices (d : SineDiagram A) : SineFamily (sineCoarse d) := fun c =>
  let h : ∀ a : Quotient d.1, sineComponent d (d.2 a) = c ↔ sineComponent d a = c :=
    fun a => by
      rw [(sineComponent_eq d (d.2 a) a).mpr (Perm.SameCycle.rfl.apply_left)]
  let σ := d.2.subtypePerm h
  sineSingleFromLabels (sineSliceMap d c) (sineSliceMap_surjective d c) σ
    ⟨σ.bijective.bijOn_univ,by
      intro a _ b _
      exact Perm.sameCycle_subtypePerm.mpr ((sineComponent_eq d a.val b.val).mp
        (a.property.trans b.property.symm))⟩

theorem sineSlices_step (d : SineDiagram A) (c : Quotient (sineCoarse d))
    (i j : SineFiber (sineCoarse d) c) :
    sineStep (sineForget (sineSlices d c)) i j ↔ sineStep d i.val j.val := by
  unfold sineSlices sineSingleFromLabels
  dsimp only [sineForget]
  rw [sineStep_fromLabels]
  exact Subtype.ext_iff

#print axioms sineDiagram_ext
#print axioms sineSlices_step
end Work2.Arithmetic
