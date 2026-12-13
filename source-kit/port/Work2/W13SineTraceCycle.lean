module

public import Work2.W13SineTrace
public import Work2.W13SineTraceAnchor
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! The same independent frequency variables for every ordering of a single
cycle. Merely permuting the coordinates of the frequency cube does not suffice:
one must also transform the zero-sum hyperplane, including its closing coordinate.
That map has finite order, hence determinant of absolute value one. -/
noncomputable section
open MeasureTheory Finset
namespace Work2.Arithmetic
open Model
variable {n : ℕ}

/-- Relabel the zero-sum frequencies and retain the nonzero-index coordinates. -/
def sineReorder (e : Equiv.Perm (Fin (n+1))) : Module.End ℝ (Coordinates n) where
  toFun u i := sineClosed u (e i.succ)
  map_add' u v := by
    funext i
    simp only [Pi.add_apply]
    generalize e i.succ = j
    induction j using Fin.cases with
    | zero => simp [sineClosed, Finset.sum_add_distrib, add_comm]
    | succ j => simp [sineClosed]
  map_smul' t u := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply]
    generalize e i.succ = j
    induction j using Fin.cases with
    | zero => simp [sineClosed, Finset.mul_sum]
    | succ j => simp [sineClosed]

theorem sineClosed_reorder (e : Equiv.Perm (Fin (n+1))) (u : Coordinates n) :
    sineClosed (sineReorder e u) = sineClosed u ∘ e := by
  funext i
  induction i using Fin.cases with
  | zero =>
    have h := (Equiv.sum_comp e (sineClosed u)).trans (sineClosed_sum u)
    rw [Fin.sum_univ_succ] at h
    rw [Function.comp_apply, eq_neg_of_add_eq_zero_left h]
    simp only [sineClosed, Fin.cons_zero]
    rfl
  | succ i =>
    simp only [sineClosed, Fin.cons_succ]
    rfl

private theorem sineReorder_mul (e f : Equiv.Perm (Fin (n+1))) :
    sineReorder (e*f) = sineReorder f * sineReorder e := by
  apply LinearMap.ext
  intro u
  funext i
  change sineClosed u (e (f i.succ)) = sineClosed (sineReorder e u) (f i.succ)
  rw [sineClosed_reorder]
  rfl

private theorem sineReorder_one (n : ℕ) :
    sineReorder (1 : Equiv.Perm (Fin (n+1))) = 1 := by
  apply LinearMap.ext
  intro u
  funext i
  change sineClosed u i.succ = u i
  simp [sineClosed]

private theorem sineReorder_pow (e : Equiv.Perm (Fin (n+1))) (k : ℕ) :
    sineReorder (e^k) = sineReorder e ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, sineReorder_one]
  | succ k ih => rw [pow_succ', sineReorder_mul, ih, pow_succ]

theorem sineReorder_preserving (e : Equiv.Perm (Fin (n+1))) :
    MeasurePreserving (sineReorder e) volume volume := by
  let k := Fintype.card (Equiv.Perm (Fin (n+1)))
  have hk : 0 < k := Fintype.card_pos
  have hT : sineReorder e ^ k = 1 := by
    rw [← sineReorder_pow, show e ^ k = 1 from pow_card_eq_one, sineReorder_one]
  have hd : |LinearMap.det (sineReorder e)| = 1 := by
    apply (pow_eq_one_iff_of_nonneg (abs_nonneg _) hk.ne').mp
    rw [← abs_pow, ← map_pow, hT, map_one, abs_one]
  have hn : LinearMap.det (sineReorder e) ≠ 0 :=
    abs_ne_zero.mp (hd ▸ one_ne_zero)
  refine ⟨(sineReorder e).continuous_on_pi.measurable, ?_⟩
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hn, abs_inv, hd]
  simp

private theorem integral_relabel {k : ℕ} {T : Coordinates k → Coordinates k}
    {H : Coordinates k → ℂ} (hT : MeasurePreserving T volume volume) (hH : Integrable H) :
    Integrable (H ∘ T) ∧ (∫ x, H x) = ∫ x, (H ∘ T) x := by
  refine ⟨hT.integrable_comp_of_integrable hH, ?_⟩
  have hi : AEStronglyMeasurable H (Measure.map T volume) := by
    rw [hT.map_eq]
    exact hH.aestronglyMeasurable
  exact (congrArg (fun μ => ∫ x, H x ∂μ) hT.map_eq.symm).trans
    (integral_map hT.measurable.aemeasurable hi)

/-- A connected sine trace for an arbitrary cyclic order `e`. The free
integration coordinates are independent of `e`, so traces of different orders
can be summed before integration. This statement has no bandwidth assumption. -/
theorem sine_cycle_common_anchor (σ e : Equiv.Perm (Fin (n+1)))
    (he : ∀ i, σ (e i) = e (finRotate (n+1) i))
    (F : Coordinates (n+1) → ℂ) (hF : Integrable F) :
    Integrable (fun u : Coordinates n => sineAnchorOverlap (sineReorder e u) *
      Model.fourier F (sineClosed u)) ∧
    (∫ x : Coordinates (n+1), F x * ∏ i, (sineKernel (x (σ i)-x i):ℂ)) =
      ∫ u : Coordinates n, sineAnchorOverlap (sineReorder e u) *
        Model.fourier F (sineClosed u) := by
  obtain ⟨_, hi, hv⟩ := sine_permutation_trace σ F hF
  let P := fun x : Coordinates (n+1) => x ∘ e.symm
  have hp : MeasurePreserving P volume volume :=
    volume_preserving_arrowCongr' e (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)
  obtain ⟨hi', hv'⟩ := integral_relabel hp hi
  let G := fun w : Coordinates (n+1) => Model.fourier F (w ∘ e.symm)
  have hr : (fun ξ : Coordinates (n+1) => (∏ i, sineBandIndicator (ξ i)) *
      Model.fourier F (fun i => ξ i-ξ (σ.symm i))) ∘ P =
      (fun ξ : Coordinates (n+1) => (∏ i, sineBandIndicator (ξ i)) *
        G (fun i => ξ i-ξ ((finRotate (n+1)).symm i))) := by
    funext ξ
    dsimp only [Function.comp_apply, P, G]
    rw [e.symm.prod_comp (fun i => sineBandIndicator (ξ i))]
    congr 2
    funext i
    have hh : e.symm (σ.symm i) = (finRotate (n+1)).symm (e.symm i) := by
      apply (finRotate (n+1)).injective
      apply e.injective
      rw [← he, e.apply_symm_apply, σ.apply_symm_apply, Equiv.apply_symm_apply, e.apply_symm_apply]
    simp only [hh, Function.comp_apply]
  rw [hr] at hi' hv'
  obtain ⟨ha, hb⟩ := sine_cube_to_anchor G hi'
  obtain ⟨ha', hb'⟩ := integral_relabel (sineReorder_preserving e) ha
  have hc (u : Coordinates n) : G (sineClosed (sineReorder e u)) = Model.fourier F (sineClosed u) := by
    unfold G
    rw [sineClosed_reorder]
    simp [Function.comp_def]
  simp only [Function.comp_def, hc] at ha' hb'
  exact ⟨ha', hv.trans (hv'.trans (hb.trans hb'))⟩

/-- The actual connected trace with one minus the range in the strict band. -/
theorem sine_cycle_strict_trace (σ e : Equiv.Perm (Fin (n+1)))
    (he : ∀ i, σ (e i) = e (finRotate (n+1) i))
    (F : Coordinates (n+1) → ℂ) (hF : Integrable F)
    (hb : ∀ w, Model.fourier F w ≠ 0 → ∑ i, |w i| < 2) :
    Integrable (fun u : Coordinates n => ((1 - sinePrefixRange (sineReorder e u) : ℝ) : ℂ) *
      Model.fourier F (sineClosed u)) ∧
    (∫ x : Coordinates (n+1), F x * ∏ i, (sineKernel (x (σ i)-x i):ℂ)) =
      ∫ u : Coordinates n, ((1 - sinePrefixRange (sineReorder e u) : ℝ) : ℂ) *
        Model.fourier F (sineClosed u) := by
  have h (u : Coordinates n) : sineAnchorOverlap (sineReorder e u) * Model.fourier F (sineClosed u) =
      ((1 - sinePrefixRange (sineReorder e u) : ℝ) : ℂ) * Model.fourier F (sineClosed u) := by
    by_cases hz : Model.fourier F (sineClosed u) = 0
    · simp [hz]
    have hw : ∑ i, |sineClosed (sineReorder e u) i| < 2 := by
      rw [sineClosed_reorder]
      exact (Equiv.sum_comp e (fun i => |sineClosed u i|)).trans_lt (hb _ hz)
    rw [(sineAnchorOverlap_strict _ hw).2]
  have ht := sine_cycle_common_anchor σ e he F hF
  simp_rw [h] at ht
  exact ht

#print axioms sineReorder_preserving
#print axioms sine_cycle_common_anchor
#print axioms sine_cycle_strict_trace
end Work2.Arithmetic
