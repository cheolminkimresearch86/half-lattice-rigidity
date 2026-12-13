module
public import Work2.W13SineDiagram
@[expose] public section

/-! Assemble an arbitrary family of single cycles. Recovering the orbit
partition and the individual steps proves that every diagram occurs once. -/
noncomputable section
open Equiv Finset Classical
namespace Work2.Arithmetic

variable {A : Type*}

theorem sineSame_sigma {I : Type*} {B : I → Type*}
    (σ : ∀ c, Perm (B c)) (hσ : ∀ c, (σ c).IsCycleOn Set.univ)
    (x y : Σ c, B c) :
    (Perm.sigmaCongrRightHom B σ).SameCycle x y ↔ x.1 = y.1 := by
  rcases x with ⟨c,x⟩
  rcases y with ⟨d,y⟩
  change _ ↔ c = d
  constructor
  · rintro ⟨n,hn⟩
    rw [← map_zpow] at hn
    exact congrArg Sigma.fst hn
  · intro h
    subst d
    obtain ⟨n,hn⟩ := (hσ c).2 (Set.mem_univ x) (Set.mem_univ y)
    refine ⟨n,?_⟩
    rw [← map_zpow]
    change (⟨c, (σ c ^ n) x⟩ : Σ c, B c) = ⟨c,y⟩
    rw [hn]

abbrev SineComponents (A : Type*) := (r : Setoid A) × SineFamily r

abbrev SineLocal {r : Setoid A} (u : SineFamily r) (c : Quotient r) :=
  Quotient (u c).1

def sineMergeLabel {r : Setoid A} (u : SineFamily r) (i : A) : Σ c, SineLocal u c :=
  ⟨Quotient.mk r i,Quotient.mk _ ⟨i,rfl⟩⟩

theorem sineMergeLabel_fiber {r : Setoid A} (u : SineFamily r) (c : Quotient r)
    (i : SineFiber r c) :
    sineMergeLabel u i.val = ⟨c, Quotient.mk (u c).1 i⟩ := by
  rcases i with ⟨i,rfl⟩
  rfl

theorem sineMergeLabel_surjective {r : Setoid A} (u : SineFamily r) :
    Function.Surjective (sineMergeLabel u) := by
  rintro ⟨c,b⟩
  obtain ⟨i,rfl⟩ := Quotient.exists_rep b
  exact ⟨i.val,sineMergeLabel_fiber u c i⟩

def sineMergePerm {r : Setoid A} (u : SineFamily r) : Perm (Σ c, SineLocal u c) :=
  Perm.sigmaCongrRightHom (SineLocal u) (fun c => (u c).2.val)

def sineMerge {r : Setoid A} (u : SineFamily r) : SineDiagram A :=
  sineFromLabels (sineMergeLabel u) (sineMergeLabel_surjective u) (sineMergePerm u)

/-- Quotient labels of the merged diagram, regrouped by their cycle. -/
def sineMergeEquiv {r : Setoid A} (u : SineFamily r) :
    Quotient (sineMerge u).1 ≃ Σ c, SineLocal u c :=
  Setoid.quotientKerEquivOfSurjective (sineMergeLabel u) (sineMergeLabel_surjective u)

theorem sineMergeEquiv_mk {r : Setoid A} (u : SineFamily r) (i : A) :
    sineMergeEquiv u (Quotient.mk (sineMerge u).1 i) = sineMergeLabel u i := rfl

theorem sineMergeEquiv_perm {r : Setoid A} (u : SineFamily r) (b : Quotient (sineMerge u).1) :
    sineMergeEquiv u ((sineMerge u).2 b) = sineMergePerm u (sineMergeEquiv u b) :=
  (sineMergeEquiv u).apply_symm_apply _

theorem sineMerge_coarse {r : Setoid A} (u : SineFamily r) :
    sineCoarse (sineMerge u) = r := by
  apply Setoid.ext
  intro i j
  rw [sineMerge, sineSame_fromLabels, sineMergePerm,
    sineSame_sigma _ (fun c => (u c).2.property)]
  exact Quotient.eq

theorem sineMerge_step {r : Setoid A} (u : SineFamily r) (c : Quotient r)
    (i j : SineFiber r c) :
    sineStep (sineMerge u) i.val j.val ↔ sineStep (sineForget (u c)) i j := by
  rw [sineMerge,sineStep_fromLabels,sineMergeLabel_fiber u c i,sineMergeLabel_fiber u c j]
  exact sigma_mk_injective.eq_iff

theorem sineMerge_slices (d : SineDiagram A) : sineMerge (sineSlices d) = d := by
  apply sineDiagram_ext
  intro i j
  by_cases h : Quotient.mk (sineCoarse d) i = Quotient.mk (sineCoarse d) j
  · let c := Quotient.mk (sineCoarse d) i
    let x : SineFiber (sineCoarse d) c := ⟨i,rfl⟩
    let y : SineFiber (sineCoarse d) c := ⟨j,h.symm⟩
    exact (sineMerge_step (sineSlices d) c x y).trans (sineSlices_step d c x y)
  · constructor
    · intro hij
      have he := sineStep_same hij
      rw [sineMerge_coarse] at he
      exact (h he).elim
    · intro hij
      exact (h (sineStep_same hij)).elim

theorem sineMerge_injective :
    Function.Injective (fun p : SineComponents A => sineMerge p.2) := by
  rintro ⟨r,u⟩ ⟨s,v⟩ h
  change sineMerge u = sineMerge v at h
  have hrs : r = s := (sineMerge_coarse u).symm.trans
    ((congrArg sineCoarse h).trans (sineMerge_coarse v))
  subst s
  suffices u=v by subst v; rfl
  funext c
  apply sineForget_injective
  apply sineDiagram_ext
  intro i j
  rw [←sineMerge_step, ←sineMerge_step, h]

/-- Canonical bijection from a coarser partition equipped with a single-cycle
diagram on each fiber to all occurrence partitions with a block permutation. -/
def sineAssembly (A : Type*) : SineComponents A ≃ SineDiagram A :=
  Equiv.ofBijective (fun p => sineMerge p.2)
    ⟨sineMerge_injective,fun d => ⟨⟨sineCoarse d,sineSlices d⟩,sineMerge_slices d⟩⟩

#print axioms sineMerge_coarse
#print axioms sineMerge_step
#print axioms sineAssembly
end Work2.Arithmetic
