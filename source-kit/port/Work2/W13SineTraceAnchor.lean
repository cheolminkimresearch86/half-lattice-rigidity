module

public import Work2.W13SineCycle
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! A change of variables for a single cycle of any length in the sine determinant.
The zeroth cube coordinate is the common anchor. The independent increments are
the other coordinates of the frequency vector on the zero-sum hyperplane.
The product measure on those coordinates has no Euclidean surface-measure factor. -/

noncomputable section
open MeasureTheory Finset
namespace Work2.Arithmetic

variable {n : ℕ}

/-- Close a list of free increments by adding its negative total in slot zero. -/
def sineClosed (u : Fin n → ℝ) : Fin (n+1) → ℝ := Fin.cons (-(∑ i, u i)) u

theorem sineClosed_sum (u : Fin n → ℝ) : ∑ i, sineClosed u i = 0 := by
  simp [sineClosed, Fin.sum_univ_succ]

/-- Starting height zero followed by all partial sums of the free increments. -/
def sinePrefix (u : Fin n → ℝ) (i : Fin (n+1)) : ℝ :=
  ∑ j : Fin n, if j.succ ≤ i then u j else 0

@[simp] theorem sinePrefix_zero (u : Fin n → ℝ) : sinePrefix u 0 = 0 := by
  simp [sinePrefix]

@[simp] theorem sinePrefix_last (u : Fin n → ℝ) : sinePrefix u (Fin.last n) = ∑ i, u i := by
  simp [sinePrefix, Fin.le_last]

theorem sinePrefix_step (u : Fin n → ℝ) (i : Fin n) :
    sinePrefix u i.succ - sinePrefix u i.castSucc = u i := by
  unfold sinePrefix
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp [Fin.succ_le_castSucc_iff]
  · intro j _ hj
    have h : j.succ ≤ i.succ ↔ j.succ ≤ i.castSucc := by
      simp only [Fin.succ_le_succ_iff, Fin.succ_le_castSucc_iff]
      exact ⟨fun h => lt_of_le_of_ne h hj, fun h => h.le⟩
    simp [h]
  · simp

/-- The anchor cancels at every vertex, including the closing edge. -/
theorem sinePrefix_cycle (u : Fin n → ℝ) (z : ℝ) :
    (fun i => (z+sinePrefix u i) - (z+sinePrefix u ((finRotate (n+1)).symm i))) =
      sineClosed u := by
  funext i
  induction i using Fin.cases with
  | zero =>
    have h : (finRotate (n+1)).symm 0 = Fin.last n :=
      (finRotate (n+1)).symm_apply_eq.mpr finRotate_last.symm
    simp [h, sineClosed]
  | succ i =>
    have h : (finRotate (n+1)).symm i.succ = i.castSucc :=
      (finRotate (n+1)).symm_apply_eq.mpr (finRotate_of_lt i.isLt).symm
    simp only [h, sineClosed, Fin.cons_succ, add_sub_add_left_eq_sub, sinePrefix_step]

/-- The cumulative-sum matrix is unit lower triangular. Splitting off its first
input coordinate therefore gives an exact measure-preserving parametrization. -/
theorem sineAnchor_preserving (n : ℕ) :
    MeasurePreserving (fun p : ℝ × (Fin n → ℝ) => fun i => p.1+sinePrefix p.2 i)
      (volume.prod volume) volume := by
  let A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j => if j ≤ i then 1 else 0
  have hA : A.IsLowerTriangular := by
    intro i j h
    change i < j at h
    exact ite_eq_right (not_le.mpr h)
  have hd : A.det = 1 := by rw [Matrix.det_of_isLowerTriangular A hA]; simp [A]
  have hT : MeasurePreserving (Matrix.toLin' A) volume volume := by
    refine ⟨(Matrix.toLin' A).continuous_on_pi.measurable, ?_⟩
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [hd]; norm_num)]
    simp [hd]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have he : MeasurePreserving e.symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have eq : Matrix.toLin' A ∘ e.symm =
      (fun p : ℝ × (Fin n → ℝ) => fun i => p.1+sinePrefix p.2 i) := by
    funext p i
    change (∑ j, A i j * (e.symm p) j) = _
    rw [Fin.sum_univ_succ]
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.zero_succAbove, A, sinePrefix, ite_mul]
  rw [← eq]
  exact hT.comp he

/-- Common-anchor sine overlap in an arbitrary fixed order. -/
def sineAnchorOverlap (u : Fin n → ℝ) : ℂ :=
  ∫ z : ℝ, ∏ i, sineBandIndicator (z+sinePrefix u i)

/-- Unrestricted change of variables. The hypothesis is ordinary integrability
of the actual cube integrand. Both the integrability and value of its reduced
integral are retained, which allows finite sums of cycles under an integral. -/
theorem sine_cube_to_anchor (G : (Fin (n+1) → ℝ) → ℂ)
    (hG : Integrable (fun x : Fin (n+1) → ℝ =>
      (∏ i, sineBandIndicator (x i)) * G (fun i => x i-x ((finRotate (n+1)).symm i)))) :
    Integrable (fun u : Fin n → ℝ => sineAnchorOverlap u * G (sineClosed u)) ∧
    (∫ x : Fin (n+1) → ℝ, (∏ i, sineBandIndicator (x i)) *
      G (fun i => x i-x ((finRotate (n+1)).symm i))) =
        ∫ u : Fin n → ℝ, sineAnchorOverlap u * G (sineClosed u) := by
  let f (x : Fin (n+1) → ℝ) :=
    (∏ i, sineBandIndicator (x i)) * G (fun i => x i-x ((finRotate (n+1)).symm i))
  let T := fun p : ℝ × (Fin n → ℝ) => fun i => p.1+sinePrefix p.2 i
  have hT : MeasurePreserving T (volume.prod volume) volume := sineAnchor_preserving n
  have h : Integrable (f ∘ T) (volume.prod volume) := hT.integrable_comp_of_integrable hG
  have he (u : Fin n → ℝ) :
      (∫ z : ℝ, (f ∘ T) (z,u)) = sineAnchorOverlap u * G (sineClosed u) := by
    simp only [f, T, Function.comp_apply, sinePrefix_cycle, integral_mul_const, sineAnchorOverlap]
  refine ⟨?_, ?_⟩
  · simp_rw [← he]
    exact h.integral_prod_right
  · change (∫ x, f x) = _
    calc
      _ = ∫ p, (f ∘ T) p ∂(volume.prod volume) := by
        have hi : AEStronglyMeasurable f (Measure.map T (volume.prod volume)) := by
          rw [hT.map_eq]
          exact hG.aestronglyMeasurable
        exact (congrArg (fun μ => ∫ x, f x ∂μ) hT.map_eq.symm).trans
          (integral_map hT.measurable.aemeasurable hi)
      _ = _ := by rw [integral_prod_symm _ h]; simp_rw [he]

def sinePrefixRange (u : Fin n → ℝ) : ℝ :=
  univ.sup' univ_nonempty (sinePrefix u) - univ.inf' univ_nonempty (sinePrefix u)

/-- The strict total Fourier band removes the positive part of the overlap.
The closed vector is used here so the bound involves the closing increment too. -/
theorem sineAnchorOverlap_strict (u : Fin n → ℝ) (hb : ∑ i, |sineClosed u i| < 2) :
    0 < 1 - sinePrefixRange u ∧ sineAnchorOverlap u = ((1 - sinePrefixRange u : ℝ) : ℂ) := by
  let S (i : Fin (n+1)) := univ.filter fun j : Fin (n+1) => 0 < j ∧ j ≤ i
  have hc (i j : Fin (n+1)) : S i ⊆ S j ∨ S j ⊆ S i := by
    have mono : Monotone S := by
      intro i j hij a ha
      simp only [S, Finset.mem_filter, mem_univ, true_and] at ha ⊢
      exact ⟨ha.1, ha.2.trans hij⟩
    exact (le_total i j).imp (@mono i j) (@mono j i)
  have he (i : Fin (n+1)) : (∑ j ∈ S i, sineClosed u j) = sinePrefix u i := by
    simp [S, Finset.sum_filter, Fin.sum_univ_succ, sineClosed, sinePrefix]
  obtain ⟨lo,hi,hminmax,hpos,hover⟩ := closed_cycle_band (sineClosed u) (sineClosed_sum u) hb S hc
  simp only [he] at hminmax hpos hover
  have hhi : univ.sup' univ_nonempty (sinePrefix u) = sinePrefix u hi :=
    le_antisymm (sup'_le _ _ (fun i _ => (hminmax i).2)) (le_sup' _ (mem_univ _))
  have hlo : univ.inf' univ_nonempty (sinePrefix u) = sinePrefix u lo :=
    le_antisymm (inf'_le _ (mem_univ _)) (le_inf' _ _ (fun i _ => (hminmax i).1))
  rw [sinePrefixRange, hhi, hlo]
  exact ⟨hpos, hover⟩

#print axioms sinePrefix_cycle
#print axioms sineAnchor_preserving
#print axioms sine_cube_to_anchor
#print axioms sineAnchorOverlap_strict
end Work2.Arithmetic
