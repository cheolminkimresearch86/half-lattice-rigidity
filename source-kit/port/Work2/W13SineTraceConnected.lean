module

public import Work2.W13SineTracePhysical
public import Work2.W13SineWick
public import Work2.SinePermutationIntegral

@[expose] public section
set_option backward.isDefEq.respectTransparency false
/-! The connected physical sine statistic. Each partition of the original
arguments gives a diagonal. Each order of its blocks contributes the actual
product of sine kernels integrated on that diagonal. We include the sign and
divide by the number of linear presentations of an oriented cycle. -/
noncomputable section
open MeasureTheory Finset Classical
open scoped FourierTransform
namespace Work2.Arithmetic
open Model
local instance instSetoidTrace (A : Type*) [Finite A] : Fintype (Setoid A) := Fintype.ofFinite _
local instance instQuotientTrace {A : Type*} [Finite A] (s : Setoid A) : Fintype (Quotient s) :=
  Fintype.ofFinite _
variable {n : ℕ} {B : Type*} [Fintype B]

def sinePhysicalAverage (b : Fin (n+1) → B) (F : SchwartzMap (Coordinates (n+1)) ℂ) :=
  (∑ p ∈ labelOrders univ, sinePhysicalOrder b F p) * (-1:ℂ)^(Fintype.card B-1) / Fintype.card B

def sinePhysicalConnected (F : SchwartzMap (Coordinates (n+1)) ℂ) :=
  ∑ s : Setoid (Fin (n+1)), sinePhysicalAverage (Quotient.mk s) F

theorem sine_physical_average (b : Fin (n+1) → B) (onto : Function.Surjective b)
    (F : SchwartzMap (Coordinates (n+1)) ℂ) (hF : StrictTest F) :
    Integrable (fun u => Model.fourier F (sineClosed u) *
      (sineOrderAverage (sineBlockSum b (sineClosed u)) : ℂ)) ∧
    sinePhysicalAverage b F = ∫ u, Model.fourier F (sineClosed u) *
      (sineOrderAverage (sineBlockSum b (sineClosed u)) : ℂ) := by
  have : Nonempty B := ⟨b 0⟩
  let P := labelOrders (univ : Finset B)
  let I := fun (p : List B) (u : Coordinates n) =>
    Model.fourier F (sineClosed u) * sineOrderWeight p (sineBlockSum b (sineClosed u))
  have hI (p : List B) : Integrable (I p) :=
    sineClosed_integrable_mul F hF _ ((continuous_sineOrderWeight p).comp (continuous_sineBlockSum b))
  have hi := integrable_finsetSum P (fun p _ => hI p)
  have h (u : Coordinates n) : Model.fourier F (sineClosed u) *
      (sineOrderAverage (sineBlockSum b (sineClosed u)) : ℂ) =
      (∑ p ∈ P, I p u) * (-1:ℂ)^(Fintype.card B-1) / Fintype.card B := by
    unfold sineOrderAverage
    dsimp only [I, P, sineOrderWeight]
    rw [← Finset.mul_sum, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sum]
    push_cast
    ring
  simp_rw [h]
  refine ⟨(hi.mul_const _).div_const _, ?_⟩
  rw [integral_div, integral_mul_const, integral_finsetSum P (fun p _ => hI p)]
  unfold sinePhysicalAverage
  rw [sum_congr rfl (fun p hp => sine_physical_order b onto F hF p hp)]

/-- One joint frequency integral for all occurrence identifications and
all cyclic orders of their blocks. -/
theorem sine_physical_connected (F : SchwartzMap (Coordinates (n+1)) ℂ) (hF : StrictTest F) :
    sinePhysicalConnected F =
      ∫ u, sineConnectedIntegral (sineClosed u) * Model.fourier F (sineClosed u) := by
  have h (s : Setoid (Fin (n+1))) :=
    sine_physical_average (Quotient.mk s) Quotient.mk_surjective F hF
  let I := fun (s : Setoid (Fin (n+1))) (u : Coordinates n) =>
    Model.fourier F (sineClosed u) * (sineOrderAverage (sineBlockSum (Quotient.mk s) (sineClosed u)) : ℂ)
  have hi (s) : Integrable (I s) := (h s).1
  have he (s) : sinePhysicalAverage (Quotient.mk s) F = ∫ u, I s u := (h s).2
  unfold sinePhysicalConnected
  simp_rw [he]
  rw [← integral_finsetSum univ (fun s _ => hi s)]
  apply integral_congr_ae
  filter_upwards with u
  dsimp only [I]
  rw [← Finset.mul_sum]
  by_cases hz : Model.fourier F (sineClosed u) = 0
  · simp [hz]
  have hb : ∑ i, |sineClosed u i| < 2 := hF.2 (subset_tsupport _ hz)
  rw [sine_connected_integral_eq _ (sineClosed_sum u) hb, sineConnected,
    Complex.ofReal_sum, mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  have hb' : sineBlockSum (Quotient.mk s) (sineClosed u) = sineBlockFreq (sineClosed u) s := by
    funext c
    unfold sineBlockSum sineBlockFreq
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp_all only
  rw [hb']

theorem sine_physical_connected_higher (hn : 2 ≤ n)
    (F : SchwartzMap (Coordinates (n+1)) ℂ) (hF : StrictTest F) :
    sinePhysicalConnected F = 0 := by
  rw [sine_physical_connected F hF]
  apply integral_eq_zero_of_ae
  filter_upwards with u
  by_cases hz : Model.fourier F (sineClosed u) = 0
  · simp [hz]
  have hb : ∑ i, |sineClosed u i| < 2 := hF.2 (subset_tsupport _ hz)
  rw [sine_connected_integral_higher _ (by simp; omega) (sineClosed_sum u) hb, zero_mul]
  rfl

theorem sine_physical_connected_pair (F : SchwartzMap (Coordinates 2) ℂ) (hF : StrictTest F) :
    sinePhysicalConnected F = ∫ t : ℝ, ((|t|:ℝ):ℂ) * Model.fourier F ![-t,t] := by
  rw [sine_physical_connected F hF, ←(volume_preserving_funUnique (Fin 1) ℝ).integral_comp']
  apply integral_congr_ae
  filter_upwards with u
  change _ = ((|u 0|:ℝ):ℂ) * Model.fourier F ![-u 0,u 0]
  have hv : sineClosed u = ![-u 0,u 0] := by
    funext i
    fin_cases i <;> simp [sineClosed]
  rw [← hv]
  by_cases hz : Model.fourier F (sineClosed u) = 0
  · simp [hz]
  have hb : ∑ i, |sineClosed u i| < 2 := hF.2 (subset_tsupport _ hz)
  rw [sine_connected_integral_pair _ (by simp) (sineClosed_sum u) hb]
  congr 2
  simp [hv, Fin.sum_univ_two]
  ring

theorem sine_physical_connected_one (F : SchwartzMap (Coordinates 1) ℂ) (hF : StrictTest F) :
    sinePhysicalConnected F = Model.fourier F 0 := by
  rw [sine_physical_connected F hF]
  have hv (u : Coordinates 0) : sineClosed u = 0 := by
    funext i
    fin_cases i
    simp [sineClosed]
  have he : sineConnectedIntegral (0 : Coordinates 1) = 1 :=
    sine_connected_integral_one (0 : Coordinates 1) (by simp) (by simp) (by simp)
  simp_rw [hv, he]
  rw [Measure.volume_pi_eq_dirac (0 : Coordinates 0)]
  simp

/-- Tensor specialization of the actual physical integral. The right-hand
side is the anchored block used in the Wick expansion. -/
theorem sine_physical_tensor_anchored (f : Fin (n+1) → SchwartzMap ℝ ℂ)
    (F : SchwartzMap (Coordinates (n+1)) ℂ) (hF : StrictTest F)
    (he : ∀ x, F x = ∏ i, f i (x i)) :
    sinePhysicalConnected F = sineAnchored (fun i => 𝓕 (f i : ℝ → ℂ)) := by
  rw [sine_physical_connected F hF, sineAnchored]
  have hh (w : Coordinates (n+1)) :
      Model.fourier F w = ∏ i, 𝓕 (f i : ℝ → ℂ) (w i) := by
    rw [show (F : Coordinates (n+1) → ℂ) = _ from funext he]
    exact fourier_coordinate_tensor _ _
  simp_rw [hh]

#print axioms sine_physical_average
#print axioms sine_physical_connected
#print axioms sine_physical_connected_higher
#print axioms sine_physical_connected_pair
#print axioms sine_physical_connected_one
#print axioms sine_physical_tensor_anchored
end Work2.Arithmetic
