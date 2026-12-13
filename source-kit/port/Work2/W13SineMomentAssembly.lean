module
public import Work2.W13SineAssembly
public import Work2.W13SineDiagramIntegral
@[expose] public section

/-! The physical permutation integrals factor without a multiplicity
correction. The coordinate change preserves the full product Lebesgue measure. -/
noncomputable section
open Finset Classical MeasureTheory
namespace Work2.Arithmetic

theorem sine_volume_uncurry {I : Type*} [Fintype I] (B : I → Type*) [∀ i, Fintype (B i)] :
    MeasurePreserving (MeasurableEquiv.piCurry (fun i (_ : B i) => ℝ)).symm volume volume where
  measurable := (MeasurableEquiv.piCurry _).symm.measurable
  map_eq := by
    refine (Measure.pi_eq fun s _ => ?_).symm
    rw [MeasurableEquiv.map_apply,Fintype.prod_sigma]
    have he : (MeasurableEquiv.piCurry (fun i (_ : B i) => ℝ)).symm ⁻¹' Set.pi Set.univ s =
        Set.pi Set.univ (fun i => Set.pi Set.univ (fun j => s ⟨i,j⟩)) := by
      ext x
      simp only [Set.mem_preimage,Set.mem_pi, Set.mem_univ, forall_const, Sigma.forall]
      rfl
    rw [he,volume_pi_pi]
    simp_rw [volume_pi_pi]

theorem sine_integral_of_equiv {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (F : (A → ℝ) → ℂ) :
    (∫ y, F y) = ∫ z : B → ℝ, F (z ∘ e) := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : B => ℝ) e
  have h : MeasurePreserving E.symm volume volume :=
    MeasurePreserving.symm E (volume_measurePreserving_piCongrLeft _ e)
  rw [← h.integral_comp' F]
  apply integral_congr_ae
  filter_upwards with z
  apply congrArg F
  funext a
  exact Equiv.piCongrLeft_symm_apply _ _ _ _

local instance instSetoidSineMomentAssembly (A : Type*) [Finite A] : Fintype (Setoid A) :=
  Fintype.ofFinite _
local instance instQuotientSineMomentAssembly {A : Type*} [Finite A] (s : Setoid A) :
    Fintype (Quotient s) := Fintype.ofFinite _

variable {A : Type*} [Fintype A]

private def sinePhysical (f : A → ℝ → ℂ) (d : SineDiagram A) (y : Quotient d.1 → ℝ) : ℂ :=
  (∏ i, f i (y (Quotient.mk d.1 i))) * ∏ c, (sineKernel (y (d.2 c) - y c) : ℂ)

private theorem sinePhysical_merge (f : A → ℝ → ℂ) {r : Setoid A} (u : SineFamily r)
    (z : (c : Quotient r) → SineLocal u c → ℝ) :
    sinePhysical f (sineMerge u) ((fun a : Σ c, SineLocal u c => z a.1 a.2) ∘ sineMergeEquiv u) =
      ∏ c : Quotient r, sinePhysical (fun i : SineFiber r c => f i.val) (sineForget (u c)) (z c) := by
  let y : (Σ c, SineLocal u c) → ℝ := fun a => z a.1 a.2
  unfold sinePhysical
  rw [Finset.prod_mul_distrib]
  congr 1
  · rw [← Fintype.prod_fiberwise (Quotient.mk r)]
    apply prod_congr rfl
    intro c _
    apply prod_congr rfl
    intro i _
    change f i.val (y (sineMergeEquiv u (Quotient.mk _ i.val))) = _
    rw [sineMergeEquiv_mk,sineMergeLabel_fiber u c i]
    rfl
  · have h := (sineMergeEquiv u).prod_comp (fun a =>
        (sineKernel (y (sineMergePerm u a) - y a) : ℂ))
    rw [Fintype.prod_sigma] at h
    refine Eq.trans ?_ h
    apply prod_congr rfl
    intro a _
    change (sineKernel (y (sineMergeEquiv u ((sineMerge u).2 a)) - y (sineMergeEquiv u a)) : ℂ) = _
    rw [sineMergeEquiv_perm]

theorem sineDiagramIntegral_merge (f : A → ℝ → ℂ) {r : Setoid A} (u : SineFamily r) :
    sineDiagramIntegral f (sineMerge u) =
      ∏ c : Quotient r, sineDiagramIntegral (fun i : SineFiber r c => f i.val) (sineForget (u c)) := by
  unfold sineDiagramIntegral
  rw [Finset.prod_mul_distrib]
  congr 1
  · rw [sineMerge_sign, Units.coe_prod, Int.cast_prod]
    rfl
  · change (∫ y, sinePhysical f (sineMerge u) y) =
      ∏ c : Quotient r, ∫ y, sinePhysical (fun i : SineFiber r c => f i.val) (sineForget (u c)) y
    rw [sine_integral_of_equiv (sineMergeEquiv u),
      ← (sine_volume_uncurry (SineLocal u)).integral_comp']
    refine Eq.trans ?_ (integral_fintype_prod_volume_eq_prod (E := fun c => SineLocal u c → ℝ)
        (fun c y => sinePhysical (fun i : SineFiber r c => f i.val) (sineForget (u c)) y))
    apply integral_congr_ae
    filter_upwards with z
    exact sinePhysical_merge f u z

/-- The ordinary moment expansion over occurrence diagrams equals a
partition sum of the products of their connected physical integrals. -/
theorem sine_diagram_integral_sum (f : A → ℝ → ℂ) :
    (∑ d : SineDiagram A, sineDiagramIntegral f d) =
      ∑ r : Setoid A, ∏ c : Quotient r, ∑ t : SineSingle (SineFiber r c),
        sineDiagramIntegral (fun i : SineFiber r c => f i.val) (sineForget t) :=
  sine_diagram_sum _ _ (fun _ u => sineDiagramIntegral_merge f u)

#print axioms sine_volume_uncurry
#print axioms sineDiagramIntegral_merge
#print axioms sine_diagram_integral_sum
end Work2.Arithmetic
