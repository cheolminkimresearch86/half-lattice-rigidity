module

public import Work2.W8PositiveWindow
public import Work2.W8AnchorTest

@[expose] public section

/-! The finite-interval formula uses actual ordinary occurrence labels and the
stationary anchor law. Its limit gives a positive functional for general
stationary processes, including conditional laws of arbitrary intensity. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ComplexConjugate
namespace Work2.W8
open Model

def intervalLabels (C : Config) (B : ℝ) : Finset C.Label := by
  classical
  exact ((C.locallyFinite 0 B).toFinset.sigma (fun _ => Finset.univ)).filter (fun l => l.1∈Ico 0 B)

@[simp] theorem mem_intervalLabels (C : Config) (B : ℝ) (l : C.Label) :
    l ∈ intervalLabels C B ↔ l.1 ∈ Ico 0 B := by
  classical
  simp only [intervalLabels,Finset.mem_filter,Finset.mem_sigma,Finset.mem_univ,true_and,and_true,
    Finite.mem_toFinset,mem_setOf_eq]
  refine ⟨fun h => h.2,fun h => ⟨⟨Ico_subset_Icc_self h,?_⟩,h⟩⟩
  exact Nat.ne_zero_of_lt l.2.isLt

def intervalField (C : Config) (B ξ : ℝ) : ℂ := field (intervalLabels C B) Sigma.fst (fun _ => 1) ξ

private theorem sample_interval_square (C : Config) (B : ℝ) {b : ℝ → ℝ} (hb : Integrable b) :
    (∑' l : C.Label × C.Label,clipped 0 B (inverseWeight b) (l.1.1,l.2.1-l.1.1)) =
      ((∫ ξ, b ξ*‖intervalField C B ξ‖^2 : ℝ):ℂ) := by
  classical
  let L := intervalLabels C B
  rw [tsum_eq_sum (s:=L ×ˢ L)]
  · rw [Finset.sum_product]
    have hf := finite_square L Sigma.fst (fun _ => 1) hb
    change _ = ((∫ ξ, b ξ*‖field L Sigma.fst (fun _ => 1) ξ‖^2 : ℝ):ℂ)
    rw [hf]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    have hi' := (mem_intervalLabels C B i).mp hi
    have hj' := (mem_intervalLabels C B j).mp hj
    simp only [clipped,zero_add,add_sub_cancel,hi',hj',and_self,if_true,one_mul,Complex.ofReal_one]
  · rintro ⟨i,j⟩ hij
    have hf : ¬(i.1∈Ico 0 B ∧ j.1∈Ico 0 B) := by
      simpa only [Finset.mem_product,L,mem_intervalLabels] using hij
    simp only [clipped,zero_add,add_sub_cancel,hf,if_false]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

theorem finite_interval_square (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 2)
    {B : ℝ} (hB : 0 < B) {b : ℝ → ℝ} (hb : Integrable b)
    (hi : Integrable (inverseWeight b) (reducedPairMeasure P X)) :
    ((1/B*(∫ ω, ∫ ξ, b ξ*‖intervalField (X ω) B ξ‖^2 ∂volume ∂P):ℝ):ℂ) =
      ∫ u, (tent B u:ℂ)*inverseWeight b u ∂reducedPairMeasure P X := by
  let μ := reducedPairMeasure P X
  letI : IsFiniteMeasureOnCompacts μ := finiteOnCompacts_reducedPairMeasure hX hm
  have hc := (continuous_inverseWeight hb).measurable
  have hi' : Integrable (clipped 0 B (inverseWeight b)) (rawAnchorLaw P X) := by
    rw [rawAnchorLaw_eq_prod hX hs hm]
    exact integrable_clipped 0 B μ hc hi
  have h := integral_rawAnchorLaw hX hi'
  rw [rawAnchorLaw_eq_prod hX hs hm,integral_clipped 0 B μ hc hi] at h
  simp_rw [sample_interval_square _ _ hb,integral_complex_ofReal] at h
  have ht (u : ℝ) : (overlap B u:ℂ)*inverseWeight b u =
      (B:ℂ)*((tent B u:ℂ)*inverseWeight b u) := by rw [overlap_eq_tent hB,Complex.ofReal_mul,mul_assoc]
  simp_rw [ht,integral_const_mul] at h
  rw [Complex.ofReal_mul,←h]
  rw [← mul_assoc, ← Complex.ofReal_mul, one_div_mul_cancel hB.ne', Complex.ofReal_one, one_mul]

theorem pairing_nonneg (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 2)
    {b : ℝ → ℝ} (hb : Integrable b) (hi : Integrable (inverseWeight b) (reducedPairMeasure P X))
    (hpos : 0 ≤ b) : 0 ≤ pairing (reducedPairMeasure P X) b := by
  apply ge_of_tendsto' (tent_limit _ hi)
  intro n
  rw [←finite_interval_square hX hs hm (by positivity) hb hi,Complex.ofReal_re]
  exact mul_nonneg (by positivity) (integral_nonneg (fun ω => integral_nonneg (fun ξ => mul_nonneg (hpos ξ) (sq_nonneg _))))

theorem pairing_mono (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 2)
    {b c : ℝ → ℝ} (hb : Integrable b) (hc : Integrable c)
    (hib : Integrable (inverseWeight b) (reducedPairMeasure P X))
    (hic : Integrable (inverseWeight c) (reducedPairMeasure P X)) (hle : b≤c) :
    pairing (reducedPairMeasure P X) b ≤ pairing (reducedPairMeasure P X) c := by
  have he : inverseWeight (c-b) = fun u => inverseWeight c u - inverseWeight b u :=
    funext (inverseWeight_sub hb hc)
  have hii : Integrable (inverseWeight (c-b)) (reducedPairMeasure P X) := by
    rw [he];exact hic.sub hib
  have H := pairing_nonneg hX hs hm (hc.sub hb) hii (fun x => sub_nonneg.mpr (hle x))
  unfold pairing at *
  rw [he,integral_sub hic hib,Complex.sub_re] at H
  linarith

#print axioms finite_interval_square
#print axioms pairing_nonneg
#print axioms pairing_mono
end Work2.W8
