module

public import Work2.MimicFactorial
public import Work2.GridComparison
public import Work2.SuspensionFactorial
public import Work2.ReferenceNull

@[expose] public section

/-! The concrete mixture's third factorial moment equals the suspended
half-grid sine determinant applied to each strictly admissible test. -/
noncomputable section
open MeasureTheory Set Filter
namespace Work2.Sharpness
open Model Suspension

def referenceGridWeight (s : Fin 3 → ℤ) : ℂ :=
  (sineDensity (fun i => (s i : ℝ)/2) : ℂ)/8

theorem referenceGridWeight_bound (s : Fin 3 → ℤ) : ‖referenceGridWeight s‖ ≤ 1 := by
  have hb := abs_sineGram_det_le (fun i => (s i : ℝ)/2)
  change |sineDensity (fun i => (s i:ℝ)/2)| ≤ _ at hb
  norm_num [Fintype.card_fin,Nat.factorial] at hb
  simp only [referenceGridWeight,norm_div,Complex.norm_real,Real.norm_eq_abs]
  norm_num
  linarith

theorem suspended_triple_reference (F : SchwartzMap (Coordinates 3) ℂ) (hF : StrictTest F) :
    (∫ x : ℝ × (ℤ → ℕ), (config x.1 x.2).factorialSum F ∂suspendedSource latticeLaw) =
      ∑' s : Fin 3 → ℤ, referenceGridWeight s * ∫ z, F (fun i => point z (s i)) ∂phaseLaw := by
  let A := fun i j k => cyclicTerm i j k factorialError
  let I (s : Fin 3 → ℤ) := ∫ z, F (fun k => point z (s k)) ∂phaseLaw
  have hweight (s : Fin 3 → ℤ) : ((∫ N, (patternMultiplicity N s : ℝ) ∂latticeLaw : ℝ):ℂ) =
      referenceGridWeight s + A 0 1 2 s + A 1 2 0 s + A 2 0 1 s := by
    have he : s = ![s 0,s 1,s 2] := by funext i; fin_cases i <;> rfl
    have hh := mimic_factorial_triples (s 0) (s 1) (s 2)
    rw [← he] at hh
    rw [hh]
    have hvec : ![((s 0):ℝ)/2,((s 1):ℝ)/2,((s 2):ℝ)/2] = (fun i => (s i : ℝ)/2) := by
      funext i; fin_cases i <;> rfl
    simp only [hvec, Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div, Complex.ofReal_ofNat,
      A,cyclicTerm,referenceGridWeight]
    ring
  have hi (i j k : Fin 3) : Summable (fun s => A i j k s * I s) :=
    summable_cell_weighted F _ (cyclicTerm_bound i j k factorialError_bound)
  have hr : Summable (fun s => referenceGridWeight s * I s) := summable_cell_weighted F _ referenceGridWeight_bound
  have hz (i j k : Fin 3) (hji : j ≠ i) (hki : k ≠ i) : (∑' s, A i j k s * I s) = 0 :=
    cyclicTerm_grid_zero F hF _ _ _ hji hki factorialError_bound factorialError_shift
  rw [expectation_factorial_grid latticeLaw lattice_sites_bounded (by decide : 0<3) F]
  change (∑' s : Fin 3 → ℤ, _ * I s) = _
  simp_rw [hweight,add_mul]
  rw [((hr.add (hi 0 1 2)).add (hi 1 2 0)).tsum_add (hi 2 0 1),
    (hr.add (hi 0 1 2)).tsum_add (hi 1 2 0), hr.tsum_add (hi 0 1 2),
    hz 0 1 2 (by decide) (by decide), hz 1 2 0 (by decide) (by decide),
    hz 2 0 1 (by decide) (by decide)]
  simp [I]

theorem grid_sine_reanchor (F : SchwartzMap (Coordinates 3) ℂ) :
    (∑' s : Fin 3 → ℤ, referenceGridWeight s * ∫ z, F (fun i => point z (s i)) ∂phaseLaw) =
      (1/4:ℂ) * ∑' k : ℤ × ℤ,
        (∫ t : ℝ, F ![t,t+(k.1:ℝ)/2,t+(k.2:ℝ)/2]) *
        referenceThree (((k.1:ℝ)/2),((k.2:ℝ)/2)) := by
  have hs (s : Fin 3 → ℤ) (a : ℤ) : referenceGridWeight (fun i => s i+a) = referenceGridWeight s := by
    simp only [referenceGridWeight,sineDensity,Int.cast_add,add_div,add_sub_add_right_eq_sub]
  rw [integral_grid_anchored (0:Fin 3) F referenceGridWeight referenceGridWeight_bound hs]
  let e := (finTwoArrowEquiv ℤ).symm
  rw [← e.tsum_eq (fun q => referenceGridWeight (offsetSites 0 q) * ∫ t, gapSection F (offsetSites 0 q) t)]
  have hterm (k : ℤ × ℤ) : referenceGridWeight (offsetSites 0 (e k)) * (∫ t, gapSection F (offsetSites 0 (e k)) t) =
      (1/8 : ℂ) * ((∫ t : ℝ, F ![t,t+(k.1:ℝ)/2,t+(k.2:ℝ)/2]) * referenceThree (((k.1:ℝ)/2),((k.2:ℝ)/2))) := by
    have h0 : offsetSites (0:Fin 3) (e k) = ![0,k.1,k.2] := by funext i; fin_cases i <;> rfl
    rw [h0]
    have hq (t : ℝ) : gapSection F ![0,k.1,k.2] t = F ![t,t+(k.1:ℝ)/2,t+(k.2:ℝ)/2] := by
      unfold gapSection
      congr 1
      funext i
      fin_cases i <;> simp
    simp_rw [hq]
    have hx : (fun i : Fin 3 => ((![0,k.1,k.2] i:ℤ):ℝ)/2) = ![0,(k.1:ℝ)/2,(k.2:ℝ)/2] := by
      funext i; fin_cases i <;> simp
    rw [referenceGridWeight,hx]
    unfold referenceThree
    ring
  simp_rw [hterm,tsum_mul_left]
  ring

#print axioms referenceGridWeight_bound
#print axioms suspended_triple_reference
#print axioms grid_sine_reanchor
end Work2.Sharpness
