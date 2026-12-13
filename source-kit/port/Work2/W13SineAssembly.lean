module
public import Work2.W13SineMerge
@[expose] public section

/-! The permutation sign is multiplicative across the components, and
sums over diagrams can be reorganized as products of single-cycle sums. -/
noncomputable section
open Equiv Finset Classical
namespace Work2.Arithmetic

theorem sine_sign_sigma {I : Type*} {B : I → Type*} [Fintype I] [DecidableEq I]
    [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)] (σ : ∀ i, Perm (B i)) :
    Perm.sign (Perm.sigmaCongrRightHom B σ) = ∏ i, Perm.sign (σ i) := by
  let F (s : Finset I) := fun i => if i ∈ s then σ i else (1 : Perm (B i))
  have partial_sign (s : Finset I) :
      Perm.sign (Perm.sigmaCongrRightHom B (F s)) = ∏ i ∈ s, Perm.sign (σ i) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show F ∅ = 1 by funext i; simp [F], map_one, map_one,prod_empty]
    | @insert i s hi ih =>
      let e : B i ↪ Σ j, B j := Function.Embedding.sigmaMk i
      have eq : Perm.sigmaCongrRightHom B (F (insert i s)) =
          (σ i).viaFintypeEmbedding e * Perm.sigmaCongrRightHom B (F s) := by
        ext ⟨j,y⟩ : 1
        change (⟨j,F (insert i s) j y⟩ : Σ j, B j) =
          (σ i).viaFintypeEmbedding e ⟨j,F s j y⟩
        by_cases h : j = i
        · subst j
          change e (F (insert i s) i y) = (σ i).viaFintypeEmbedding e (e (F s i y))
          rw [Perm.viaFintypeEmbedding_apply_image]
          simp [F,hi]
        · have hne : (⟨j,F s j y⟩ : Σ j, B j) ∉ Set.range e := by
            rintro ⟨z,hz⟩
            exact h (congrArg Sigma.fst hz.symm)
          rw [Perm.viaFintypeEmbedding_apply_notMem_range _ _ hne]
          simp [F,h]
      rw [eq, Perm.sign_mul, Perm.viaFintypeEmbedding_sign, ih, prod_insert hi]
  simpa [F] using partial_sign univ

local instance instSetoidSineAssembly (A : Type*) [Finite A] : Fintype (Setoid A) :=
  Fintype.ofFinite _
local instance instQuotientSineAssembly {A : Type*} [Finite A] (s : Setoid A) :
    Fintype (Quotient s) := Fintype.ofFinite _

variable {A : Type*} [Fintype A]

theorem sineMerge_sign {r : Setoid A} (u : SineFamily r) :
    (sineMerge u).2.sign = ∏ c, (u c).2.val.sign := by
  change Perm.sign ((sineMergeEquiv u).symm.permCongr (sineMergePerm u)) = _
  rw [Perm.sign_permCongr]
  exact sine_sign_sigma (B := SineLocal u) (fun c => (u c).2.val)

/-- Every orbit is retained. No factor for ordering the orbits occurs. -/
theorem sine_diagram_sum {R : Type*} [CommSemiring R] (F : SineDiagram A → R)
    (G : ∀ (r : Setoid A) (c : Quotient r), SineSingle (SineFiber r c) → R)
    (h : ∀ (r : Setoid A) (u : SineFamily r), F (sineMerge u) = ∏ c, G r c (u c)) :
    (∑ d : SineDiagram A, F d) =
    ∑ r : Setoid A, ∏ c : Quotient r, ∑ t : SineSingle (SineFiber r c), G r c t := by
  rw [← (sineAssembly A).sum_comp, Fintype.sum_sigma]
  apply sum_congr rfl
  intro r _
  rw [Fintype.prod_sum]
  exact sum_congr rfl (fun u _ => h r u)

#print axioms sineMerge_sign
#print axioms sine_diagram_sum
end Work2.Arithmetic
