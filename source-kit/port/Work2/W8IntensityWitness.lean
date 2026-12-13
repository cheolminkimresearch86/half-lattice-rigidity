module

public import Work2.W8SpecifiedBump
public import Work2.W8CellL4
public import Work2.W8WindowMoments
public import Work2.W8FiniteVariance
public import Work2.AnchorBump

@[expose] public section

/-! A single strictly admissible normalized one-point test measures any stationary intensity exactly. -/
noncomputable section
open Set MeasureTheory SchwartzMap
namespace Work2.W8
open Model
def intensityWitness : SchwartzMap (Coordinates 1) ℂ := cellTensor (Cutoffs.paperAnchor 1 (by norm_num)) 0

theorem intensityWitness_strict : StrictTest intensityWitness :=
  strict_cellTensor _ (Cutoffs.paperAnchor_band _) 0 (by norm_num)

private def uniqueOccurrence (L : Type*) : (Fin 1 ↪ L) ≃ L where
  toFun v := v 0
  invFun l := ⟨fun _ => l, fun _ _ _ => Subsingleton.elim _ _⟩
  left_inv v := by ext i; exact congrArg v (Subsingleton.elim _ _)
  right_inv _ := rfl

set_option backward.isDefEq.respectTransparency false in
theorem intensityWitness_discrepancy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω→Config} (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 1) :
    factorialTestDiscrepancy P X intensityWitness = |(processIntensity P X).toReal-1| := by
  let f := Cutoffs.paperAnchor 1 (by norm_num)
  have hf : (∫x,f x)=1 := Cutoffs.paperAnchor_integral _
  have he (C : Config) : C.factorialSum intensityWitness = ∑' l:C.Label, f l.1 := by
    change (∑' v : Fin 1 ↪ C.Label, f (v 0).1) = _
    exact (uniqueOccurrence C.Label).tsum_eq (fun l => f l.1)
  have hi := (linear_statistic_campbell hX hs hm f.integrable).2
  rw [hf,Complex.real_smul,mul_one] at hi
  have hR : (∫ x : Coordinates 1,intensityWitness x*(sineDensity x:ℂ))=1 := by
    simp only [sineDensity,Matrix.det_fin_one,sub_self,sineKernel_zero,Complex.ofReal_one,mul_one]
    simp_rw [intensityWitness,cellTensor_apply]
    rw [integral_fintype_prod_volume_eq_prod (ι := Fin 1) (E := fun _ => ℝ) (fun _ x => f x)]
    simp only [Fin.prod_univ_one]
    exact hf
  unfold factorialTestDiscrepancy
  simp_rw [he]
  rw [hi,hR,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

#print axioms intensityWitness_discrepancy
end Work2.W8
