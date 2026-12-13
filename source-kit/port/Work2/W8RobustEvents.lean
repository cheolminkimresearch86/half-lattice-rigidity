module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Tactic

@[expose] public section

/-! Appendix A, the event estimates. The seven quantitative assumptions
are moment inequalities on the original process. This module proves the
event-restriction steps for the evaluated statistics. -/
open MeasureTheory Set
namespace Work2.W8
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The quadratic bound on the aligned event. Young's inequality is applied
before taking the set integral, yielding the paper's p/16 + 33t without
constructing a conditional probability. -/
theorem quadratic_event_bound {E : Set Ω} (hE : MeasurableSet E) {t m : ℝ} (ht : 0 ≤ t)
    (hm : m ≤ 1/4+(17/4)*t) (Qi Qe O : Ω → ℝ)
    (he : Integrable Qe P) (hi : Integrable (fun ω => (Qi ω-m)^2) P) (ho : Integrable O P)
    (hpos : 0 ≤ᵐ[P] O) (hdom : ∀ᵐ ω ∂P, Qe ω ≤ Qi ω+O ω)
    (hvar : (∫ ω, (Qi ω-m)^2 ∂P) ≤ 8*t+t/4) (hedge : (∫ ω, O ω ∂P) ≤ 4*t+t/4) :
    (∫ ω in E, Qe ω ∂P) ≤ 5/16 * P.real E + 42*t := by
  let X ω := (Qi ω-m)^2
  have p0 : 0 ≤ P.real E := measureReal_nonneg
  have p1 : P.real E ≤ 1 := by simpa using measureReal_mono (μ:=P) (subset_univ E)
  have hXi : Integrable X P := hi
  have hx (ω : Ω) : Qi ω ≤ m+1/16+4*X ω := by dsimp [X]; nlinarith [sq_nonneg (Qi ω-m-1/8)]
  have hs : (∫ ω in E, Qe ω ∂P) ≤ ∫ ω in E, ((m+1/16)+4*X ω)+O ω ∂P := by
    apply integral_mono_ae he.integrableOn (((integrable_const _).add ((hXi.const_mul _).integrableOn)).add ho.integrableOn)
    exact ae_restrict_of_ae (hdom.mono fun ω hw => by change Qe ω ≤ m+1/16+4*X ω+O ω; linarith [hx ω])
  rw [integral_add (f:=fun ω => m+1/16+4*X ω) ((integrable_const _).add ((hXi.const_mul _).integrableOn)) ho.integrableOn,
    integral_add (f:=fun _ => m+1/16) (g:=fun ω=>4*X ω) (integrable_const _) (hXi.const_mul _).integrableOn, integral_const_mul,
    setIntegral_const, smul_eq_mul] at hs
  have hsetX := setIntegral_le_integral (s:=E) hXi (ae_of_all P (fun x => sq_nonneg (Qi x-m)))
  have hsetO := setIntegral_le_integral (s:=E) ho hpos
  change (∫ ω, X ω ∂P) ≤ _ at hvar
  have hh := mul_le_mul_of_nonneg_left hm p0
  nlinarith [show t*P.real E ≤ t*1 from mul_le_mul_of_nonneg_left p1 ht, hsetX, hsetO]

/-- A pathwise inequality for the parity statistic on the aligned event,
including configurations with an empty window. -/
theorem phase_deficit {W N out ε : ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε) (ho : 0 ≤ out)
    (h : (1-ε)*N-2*out ≤ W) : 1-W^2 ≤ 2*|N-1|+2*ε*N+4*out := by
  nlinarith [sq_nonneg (1-W), neg_abs_le (N-1)]

/-- Converts alignment of the complex phases into the printed first
probability bound before inserting the spectral estimate. -/
theorem alignment_probability {E : Set Ω} (hE : MeasurableSet E) (W : Ω → ℂ)
    (N out : Ω → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hw : Integrable (fun ω => ‖W ω‖^2) P) (hn : Integrable N P) (ho : Integrable out P)
    (hn0 : 0 ≤ᵐ[P] N) (ho0 : 0 ≤ᵐ[P] out)
    (h : ∀ᵐ ω ∂P.restrict E, (1-ε)*N ω-2*out ω ≤ ‖W ω‖) :
    P.real E ≤ (∫ ω, ‖W ω‖^2 ∂P) + 2*(∫ ω, |N ω-1| ∂P) +
      2*ε*(∫ ω, N ω ∂P) + 4*∫ ω, out ω ∂P := by
  let H ω := ‖W ω‖^2+2*|N ω-1|+(2*ε)*N ω+4*out ω
  have ha : Integrable (fun ω => |N ω-1|) P := (hn.sub (integrable_const _)).abs
  have hH : Integrable H P := ((hw.add (ha.const_mul _)).add (hn.const_mul _)).add (ho.const_mul _)
  have h0 : 0 ≤ᵐ[P] H := by
    filter_upwards [hn0,ho0] with ω hn' ho'
    change 0 ≤ N ω at hn'
    change 0 ≤ out ω at ho'
    dsimp [H]; positivity
  have hlocal : ∀ᵐ ω ∂P.restrict E, (1:ℝ) ≤ H ω := by
    filter_upwards [h, ae_restrict_of_ae ho0] with ω hω hoω
    have hh := phase_deficit (norm_nonneg (W ω)) hε hoω hω
    dsimp [H]; linarith
  calc
    _ = ∫ _ in E, (1:ℝ) ∂P := by simp
    _ ≤ ∫ ω in E, H ω ∂P := integral_mono_ae (integrable_const _) hH.integrableOn hlocal
    _ ≤ ∫ ω, H ω ∂P := setIntegral_le_integral hH h0
    _ = _ := by
      dsimp [H]
      rw [integral_add (f:=fun ω=>‖W ω‖^2+2*|N ω-1|+(2*ε)*N ω) (g:=fun ω=>4*out ω)
        ((hw.add (ha.const_mul _)).add (hn.const_mul _)) (ho.const_mul _),
        integral_add (f:=fun ω=>‖W ω‖^2+2*|N ω-1|) (g:=fun ω=>(2*ε)*N ω)
          (hw.add (ha.const_mul _)) (hn.const_mul _), integral_add (g:=fun ω=>2*|N ω-1|) hw (ha.const_mul _)]
      simp only [integral_const_mul]

#print axioms quadratic_event_bound
#print axioms alignment_probability
end Work2.W8
