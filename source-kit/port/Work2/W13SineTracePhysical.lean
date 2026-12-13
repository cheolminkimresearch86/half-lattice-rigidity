module

public import Work2.W13SineTraceDiagonal
public import Work2.W13SineConnectedIntegral
public import Mathlib.Data.List.NodupEquivFin

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! Actual cyclic integrals on an occurrence diagonal. Labels are arbitrary
finite types. An order of those labels supplies the isomorphism with standard
cyclic coordinates, even when several of the original arguments coincide. -/
noncomputable section
open MeasureTheory Finset Classical
namespace Work2.Arithmetic
open Model
variable {n m : ℕ} {B : Type*}

/-- No division or cyclic sign is included in this individual trace. -/
def sinePhysicalOrder [Fintype B] (b : Fin (n+1) → B)
    (F : SchwartzMap (Coordinates (n+1)) ℂ) (p : List B) : ℂ :=
  ∫ y : B → ℝ, F (y ∘ b) * ∏ i : Fin p.length,
    (sineKernel (y (p.get (finRotate p.length i)) - y (p.get i)) : ℂ)

def sineOrderWeight (p : List B) (x : B → ℝ) : ℂ :=
  ((1 - (prefixPeak (p.map x) + prefixPeak (p.map fun i => -x i)) : ℝ) : ℂ)

private theorem continuous_peak_map (p : List B) : Continuous (fun x : B → ℝ => prefixPeak (p.map x)) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih =>
    simp only [List.map_cons, prefixPeak]
    exact continuous_const.max ((continuous_apply a).add ih)

theorem continuous_sineOrderWeight (p : List B) : Continuous (sineOrderWeight p) :=
  Complex.continuous_ofReal.comp (continuous_const.sub ((continuous_peak_map p).add
    ((continuous_peak_map p).comp (continuous_neg : Continuous (fun x : B → ℝ => -x)))))

theorem continuous_sineClosed (n : ℕ) : Continuous (@sineClosed n) := by
  have h := (sineTotal_continuous n).comp
    (continuous_id.prodMk (continuous_const (y := (0:ℝ))))
  simpa only [Function.comp_def, id_eq, sineTotal_zero] using h

theorem sineClosed_compact (F : SchwartzMap (Coordinates (n+1)) ℂ) (hF : StrictTest F) :
    HasCompactSupport (fun u => Model.fourier F (sineClosed u)) := by
  let tail := fun x : Coordinates (n+1) => fun i : Fin n => x i.succ
  refine exists_compact_iff_hasCompactSupport.mp
    ⟨tail '' tsupport (Model.fourier F), hF.1.image (by unfold tail; fun_prop : Continuous tail), ?_⟩
  intro u hu
  exact image_eq_zero_of_notMem_tsupport (fun hv =>
    hu ⟨sineClosed u, hv, by funext i; simp [sineClosed, tail]⟩)

theorem sineClosed_integrable_mul (F : SchwartzMap (Coordinates (n+1)) ℂ) (hF : StrictTest F)
    (φ : Coordinates (n+1) → ℂ) (hφ : Continuous φ) :
    Integrable (fun u => Model.fourier F (sineClosed u) * φ (sineClosed u)) :=
  (((continuous_sineFourier F).comp (continuous_sineClosed n)).mul
    (hφ.comp (continuous_sineClosed n))).integrable_of_hasCompactSupport
      (sineClosed_compact F hF).mul_right

private theorem sine_order_standard (b : Fin (n+1) → Fin (m+1)) (onto : Function.Surjective b)
    (F : SchwartzMap (Coordinates (n+1)) ℂ) (hF : StrictTest F) :
    (∫ x : Coordinates (m+1), F (x ∘ b) *
      ∏ i, (sineKernel (x (finRotate (m+1) i) - x i) : ℂ)) =
    ∫ u, Model.fourier F (sineClosed u) *
      sineOrderWeight (List.ofFn (id : Fin (m+1) → _)) (sinePush b (sineClosed u)) := by
  let G := restrictLabels b onto F
  let p := List.ofFn (id : Fin (m+1) → _)
  have ht := strictTest_restrictLabels b onto F hF
  have he := (sine_cycle_peak_trace (finRotate (m+1)) 1 (fun _ => rfl)
    G G.integrable (fun w hw => ht.2 (subset_tsupport _ hw))).2
  change _ = ∫ v, sineOrderWeight p (sineClosed v) * Model.fourier G (sineClosed v) at he
  rw [← sine_diagonal_slice b onto F hF (sineOrderWeight p) (continuous_sineOrderWeight p)]
  refine he.trans ?_
  apply integral_congr_ae
  exact ae_of_all _ fun _ => mul_comm _ _

def sineBlockSum (b : Fin (n+1) → B) (x : Coordinates (n+1)) (c : B) :=
  ∑ i : Fin (n+1) with b i = c, x i

theorem continuous_sineBlockSum (b : Fin (n+1) → B) : Continuous (sineBlockSum b) := by
  unfold sineBlockSum
  fun_prop

private theorem sine_relabel_peak (e : Fin (m+1) ≃ B) (b : Fin (n+1) → B)
    (x : Coordinates (n+1)) :
    sineOrderWeight (List.ofFn (id : Fin (m+1) → _)) (sinePush (e.symm ∘ b) x) =
      sineOrderWeight (List.ofFn e) (sineBlockSum b x) := by
  have he : sinePush (e.symm ∘ b) x = sineBlockSum b x ∘ e := by
    funext j
    simp only [sinePush, sineBlockSum, Finset.sum_filter, Function.comp_apply, Equiv.symm_apply_eq]
  rw [he]
  simp only [sineOrderWeight, List.map_ofFn, Function.comp_def, id_eq]

theorem sine_physical_order [Fintype B] [Nonempty B]
    (b : Fin (n+1) → B) (onto : Function.Surjective b)
    (F : SchwartzMap (Coordinates (n+1)) ℂ) (hF : StrictTest F)
    (p : List B) (hp : p ∈ labelOrders univ) :
    sinePhysicalOrder b F p = ∫ u, Model.fourier F (sineClosed u) *
      sineOrderWeight p (sineBlockSum b (sineClosed u)) := by
  cases p with
  | nil =>
    have h := labelOrders_length hp
    simp only [List.length_nil, card_univ] at h
    exact (Fintype.card_ne_zero (α := B) h.symm).elim
  | cons a t =>
    have hall : ∀ x : B, x ∈ a :: t := fun x =>
      List.mem_toFinset.mp (by rw [(mem_labelOrders.mp hp).2]; exact mem_univ x)
    let e : Fin (t.length+1) ≃ B := (mem_labelOrders.mp hp).1.getEquivOfForallMemList _ hall
    have ho : Function.Surjective (e.symm ∘ b) := e.symm.surjective.comp onto
    have he : List.ofFn e = a :: t := List.ofFn_get _
    let E := MeasurableEquiv.arrowCongr' e (MeasurableEquiv.refl ℝ)
    have hm : MeasurePreserving E :=
      volume_preserving_arrowCongr' e (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)
    unfold sinePhysicalOrder
    rw [← hm.integral_comp']
    have hi (x : Coordinates (t.length+1)) :
        F ((E x) ∘ b) * (∏ i : Fin (a::t).length,
          (sineKernel (E x ((a::t).get (finRotate _ i)) - E x ((a::t).get i)) : ℂ)) =
        F (x ∘ (e.symm ∘ b)) * ∏ i, (sineKernel (x (finRotate _ i) - x i) : ℂ) := by
      change F (x ∘ (e.symm ∘ b)) * (∏ i : Fin (t.length+1),
        (sineKernel (x (e.symm (e (finRotate _ i))) - x (e.symm (e i))) : ℂ)) = _
      simp only [Equiv.symm_apply_apply]
    simp_rw [hi, sine_order_standard _ ho F hF, sine_relabel_peak, he]

#print axioms sineClosed_integrable_mul
#print axioms sine_physical_order
end Work2.Arithmetic
