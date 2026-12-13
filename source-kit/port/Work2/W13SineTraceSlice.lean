module

public import Work2.W13SineTraceAnchor
public import Work2.FourierTrace

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! Disintegration by total frequency. The zeroth coordinate absorbs the
total. Continuous compactly supported densities have *continuous* slice
integrals. Thus equality of total-frequency pairings gives equality at zero,
without evaluating an almost-everywhere identity on a null hyperplane. -/

noncomputable section
open MeasureTheory Finset
open scoped ContDiff
namespace Work2.Arithmetic
open Model
variable {n m : ℕ}

def sineTotal (u : Coordinates n) (q : ℝ) : Coordinates (n+1) :=
  Fin.cons (q + -(∑ i, u i)) u

@[simp] theorem sineTotal_sum (u : Coordinates n) (q : ℝ) : ∑ i, sineTotal u q i = q := by
  simp [sineTotal, Fin.sum_univ_succ, add_assoc]

@[simp] theorem sineTotal_zero (u : Coordinates n) : sineTotal u 0 = sineClosed u := by
  simp [sineTotal, sineClosed]

theorem sineTotal_continuous (n : ℕ) :
    Continuous (fun p : Coordinates n × ℝ => sineTotal p.1 p.2) := by
  apply continuous_pi
  intro i
  induction i using Fin.cases with
  | zero => simp only [sineTotal, Fin.cons_zero]; fun_prop
  | succ j => simp only [sineTotal, Fin.cons_succ]; fun_prop

theorem sineTotal_preserving (n : ℕ) :
    MeasurePreserving (fun p : Coordinates n × ℝ => sineTotal p.1 p.2)
      (volume.prod volume) volume := by
  let g := fun (u : Coordinates n) (q : ℝ) => q + -(∑ i, u i)
  have hs : MeasurePreserving (fun p : Coordinates n × ℝ => (p.1, g p.1 p.2))
      (volume.prod volume) (volume.prod volume) := by
    apply (MeasurePreserving.id volume).skew_product (g := g)
    · unfold Function.uncurry g
      fun_prop
    · exact ae_of_all _ fun u => (measurePreserving_add_right volume (-(∑ i, u i))).map_eq
  have ht := ((volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm).comp
    (Measure.measurePreserving_swap.comp hs)
  simpa [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv, Fin.zero_succAbove, g, sineTotal] using ht

def sineSlice (H : Coordinates (n+1) → ℂ) (q : ℝ) := ∫ u, H (sineTotal u q)

theorem sineSlice_continuous (H : Coordinates (n+1) → ℂ) (hH : Continuous H)
    (hK : HasCompactSupport H) : Continuous (sineSlice H) := by
  let tail := fun x : Coordinates (n+1) => fun i : Fin n => x i.succ
  let K := tail '' tsupport H
  have hkc : IsCompact K := hK.image (by unfold tail; fun_prop : Continuous tail)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuous hH
  let D := K.indicator (fun _ => C)
  have hD : Integrable D := (integrable_indicator_iff hkc.measurableSet).2
    (integrableOn_const hkc.measure_lt_top.ne)
  have hm (q : ℝ) : Continuous (fun u : Coordinates n => H (sineTotal u q)) :=
    hH.comp ((sineTotal_continuous n).comp (continuous_id.prodMk continuous_const))
  unfold sineSlice
  apply continuous_of_dominated (bound := D)
  · exact fun q => (hm q).aestronglyMeasurable
  · intro q
    filter_upwards with u
    by_cases hu : u ∈ K
    · rw [show D u = C from Set.indicator_of_mem hu _]
      exact hC _
    · have hz : sineTotal u q ∉ tsupport H := fun hv =>
        hu ⟨sineTotal u q, hv, by funext i; simp [tail, sineTotal]⟩
      simp [D, Set.indicator_of_notMem hu, image_eq_zero_of_notMem_tsupport hz]
  · exact hD
  · exact ae_of_all _ fun u => hH.comp
      ((sineTotal_continuous n).comp (continuous_const.prodMk continuous_id))

theorem sineSlice_pairing (H : Coordinates (n+1) → ℂ) (hH : Continuous H)
    (hK : HasCompactSupport H) (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ q, g q • sineSlice H q) = ∫ x, g (∑ i, x i) • H x := by
  let A := fun x : Coordinates (n+1) => g (∑ i, x i) • H x
  let T := fun p : Coordinates n × ℝ => sineTotal p.1 p.2
  have hA : Integrable A := ((hg.comp (by fun_prop : Continuous (fun x : Coordinates (n+1) =>
      ∑ i, x i))).smul hH).integrable_of_hasCompactSupport hK.smul_left
  have hT : MeasurePreserving T (volume.prod volume) volume := sineTotal_preserving n
  have hI := hT.integrable_comp_of_integrable hA
  have hi : AEStronglyMeasurable A (Measure.map T (volume.prod volume)) := by
    rw [hT.map_eq]
    exact hA.aestronglyMeasurable
  have hv : (∫ x, A x) = ∫ p, (A ∘ T) p ∂(volume.prod volume) :=
    (congrArg (fun μ => ∫ x, A x ∂μ) hT.map_eq.symm).trans
      (integral_map hT.measurable.aemeasurable hi)
  rw [integral_prod_symm _ hI] at hv
  simpa only [A, T, Function.comp_apply, sineTotal_sum, integral_smul, sineSlice] using hv.symm

theorem sineSlice_at_zero {H : Coordinates (n+1) → ℂ} {J : Coordinates (m+1) → ℂ}
    (hH : Continuous H) (hK : HasCompactSupport H)
    (hJ : Continuous J) (hL : HasCompactSupport J)
    (hp : ∀ g : ℝ → ℝ, Continuous g →
      (∫ x, g (∑ i, x i) • H x) = ∫ y, g (∑ i, y i) • J y) :
    (∫ u, H (sineClosed u)) = ∫ v, J (sineClosed v) := by
  have h₁ := sineSlice_continuous H hH hK
  have h₂ := sineSlice_continuous J hJ hL
  have he : sineSlice H =ᵐ[volume] sineSlice J := by
    apply ae_eq_of_integral_contDiff_smul_eq h₁.locallyIntegrable h₂.locallyIntegrable
    intro g hg _
    rw [sineSlice_pairing H hH hK g hg.continuous, sineSlice_pairing J hJ hL g hg.continuous]
    exact hp g hg.continuous
  simpa only [sineSlice, sineTotal_zero] using congrFun (Measure.eq_of_ae_eq he h₁ h₂) 0

#print axioms sineTotal_preserving
#print axioms sineSlice_at_zero
end Work2.Arithmetic
