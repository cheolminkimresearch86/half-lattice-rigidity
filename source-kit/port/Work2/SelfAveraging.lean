module

public import Work2.SpatialPair
public import Work2.ThreeLabelLimit
public import Work2.TwoLabelLimit

@[expose] public section

/-! The spatial pair average in the actual real L² space and its mean on
arbitrary positive probability events. -/
noncomputable section
open MeasureTheory Set Filter
open scoped FourierTransform Topology
namespace Work2

private theorem diagram_limit_sum (w f : SchwartzMap ℝ ℂ)
    (hw : ∀ x, star (w x) = w x) (hf : ∀ x, star (f x) = f x)
    (hw₁ : (∫ x, w x) = 1) :
    Tendsto (fun L : ℝ => (∑ d : PairDiagram, ∫ x : Model.Coordinates d.arity,
      diagramWeight d L w f x * (Model.sineDensity x : ℂ)) / (L:ℂ)^2)
      atTop (𝓝 ((pairReferenceValue f : ℂ)^2)) := by
  let m (d : PairDiagram) : ℂ := if d = .disjoint then (pairReferenceValue f:ℂ)^2 else 0
  have h₃ (d : PairDiagram) (hd : d.arity = 3) := three_label_reference_limit d hd w f
  have h (d : PairDiagram) : Tendsto (fun L : ℝ => (∫ x : Model.Coordinates d.arity,
      diagramWeight d L w f x * (Model.sineDensity x : ℂ)) / (L:ℂ)^2) atTop (𝓝 (m d)) := by
    cases d with
    | disjoint => exact four_label_diagram_limit w f hw hf hw₁
    | parallel => exact parallel_integral_limit w f
    | reversed => exact reversed_integral_limit w f
    | sameStarts => simpa [m,div_eq_inv_mul] using h₃ .sameStarts rfl
    | startEnd => simpa [m,div_eq_inv_mul] using h₃ .startEnd rfl
    | endStart => simpa [m,div_eq_inv_mul] using h₃ .endStart rfl
    | sameEnds => simpa [m,div_eq_inv_mul] using h₃ .sameEnds rfl
  simpa only [← Finset.sum_div, m, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    using tendsto_finsetSum Finset.univ (fun d _ => h d)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Model.Config}

/-- The canonical L² version of the real spatial average. The theorem below
identifies its representative with the physical statistic at all large scales. -/
def spatialPairLp (P : Measure Ω) (X : Ω → Model.Config) (w f : SchwartzMap ℝ ℂ) (L : ℝ) :
    Lp ℝ 2 P := by
  classical
  let Z ω := (spatialPair w f L (X ω)).re
  exact if h : MemLp Z 2 P then h.toLp Z else 0

private theorem coe_spatialPairLp {w f : SchwartzMap ℝ ℂ} {L : ℝ}
    (h : MemLp (fun ω => (spatialPair w f L (X ω)).re) 2 P) :
    (fun ω => spatialPairLp P X w f L ω) =ᵐ[P] fun ω => (spatialPair w f L (X ω)).re := by
  simpa only [spatialPairLp, dif_pos h] using h.coeFn_toLp

/-- Synthesis of the admissible first and second moment identities. The
lattice-free and lattice-based integrability derivations can use this same
result. The second moment hypothesis is instantiated by `pair_second_moment`. -/
theorem self_averaging_of_moments (h2 : Model.Matches P X 2) (w f : SchwartzMap ℝ ℂ)
    {b B : ℝ} (hb : b < 1/2)
    (hwband : tsupport (𝓕 (w : ℝ → ℂ)) ⊆ Icc (-B) B) (hfband : tsupport (𝓕 (f : ℝ → ℂ)) ⊆ Icc (-b) b)
    (hw : ∀ x, star (w x) = w x) (hf : ∀ x, star (f x) = f x) (hw₁ : (∫ x, w x) = 1)
    (hmom : ∀ L : ℝ, ∀ hL : 0<L, 4*b+2*B/L<2 →
      MemLp (fun ω => (X ω).factorialSum (pairTestAt w f L hL)) 2 P ∧
      (∫ ω, ((X ω).factorialSum (pairTestAt w f L hL))^2 ∂P) =
        ∑ d : PairDiagram, ∫ x : Model.Coordinates d.arity,
          diagramWeight d L w f x * (Model.sineDensity x : ℂ)) :
    (∀ᶠ L : ℝ in atTop, (fun ω => spatialPairLp P X w f L ω) =ᵐ[P]
      fun ω => (spatialPair w f L (X ω)).re) ∧
    Tendsto (spatialPairLp P X w f) atTop (𝓝 (Lp.const 2 P (pairReferenceValue f))) := by
  have hevp := eventual_pair_bands hb B
  have hm : ∀ᶠ L : ℝ in atTop, MemLp (fun ω => spatialPair w f L (X ω)) 2 P := by
    filter_upwards [hevp] with L h
    have hbase := (hmom L h.1 h.2.2).1
    simpa only [spatialPair,dif_pos h.1,div_eq_inv_mul] using
      hbase.const_mul (L:ℂ)⁻¹
  have hrep : ∀ᶠ L : ℝ in atTop, (fun ω => spatialPairLp P X w f L ω) =ᵐ[P]
      fun ω => (spatialPair w f L (X ω)).re :=
    hm.mono fun _ h => coe_spatialPairLp (Complex.reCLM.comp_memLp' h)
  refine ⟨hrep, L2_limit_of_moments _ _ ?_ ?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [hrep,hevp,hm] with L hr hbL hmL
    rw [integral_congr_ae hr]
    change pairReferenceValue f = ∫ ω, RCLike.re (spatialPair w f L (X ω)) ∂P
    rw [integral_re (hmL.integrable (by norm_num)), spatialPair_mean h2 w f hbL.1 hbL.2.1 hwband hfband hw₁]
    have h₁ (t : ℝ) : f t * ((1-sineKernel t^2:ℝ):ℂ) =
        ((f t).re * (1-sineKernel t^2) : ℝ) := by
      rw [Complex.ofReal_mul,Complex.conj_eq_iff_re.mp (hf t)]
    simp_rw [h₁,integral_complex_ofReal]
    rfl
  · have hz := Complex.continuous_re.continuousAt.tendsto.comp (diagram_limit_sum w f hw hf hw₁)
    have hz' : Tendsto (fun L : ℝ => ((∑ d : PairDiagram, ∫ x : Model.Coordinates d.arity,
        diagramWeight d L w f x * (Model.sineDensity x : ℂ)) / (L:ℂ)^2).re)
        atTop (𝓝 ((pairReferenceValue f)^2)) := by
      simpa only [Function.comp_def,← Complex.ofReal_pow, Complex.ofReal_re] using hz
    apply hz'.congr'
    filter_upwards [hrep,hevp] with L hr hL
    rw [← (hmom L hL.1 hL.2.2).2, ← integral_div]
    have he (ω : Ω) : ((X ω).factorialSum (pairTestAt w f L hL.1)) ^ 2 / (L:ℂ)^2 =
        (((spatialPair w f L (X ω)).re^2 : ℝ):ℂ) := by
      rw [Complex.ofReal_pow,spatialPair_real w f hw hf,spatialPair,dif_pos hL.1,div_pow]
    simp_rw [he,integral_complex_ofReal,Complex.ofReal_re]
    exact integral_congr_ae (hr.mono fun _ h => (congrArg (fun a : ℝ => a^2) h).symm)

/-- Lemma 2 specialized to the processes entering Theorem 1. -/
theorem lattice_pair_self_averaging (hX : Measurable X) (hs : Model.Stationary P X)
    (hu : Model.UnitIntensity P X) (hm : Model.LocalMoment P X 4)
    (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported)
    (h2 : Model.Matches P X 2) (h3 : Model.Matches P X 3) (h4 : Model.Matches P X 4)
    (w f : SchwartzMap ℝ ℂ) {b B : ℝ} (hb : b < 1/2)
    (hwband : tsupport (𝓕 (w : ℝ → ℂ)) ⊆ Icc (-B) B) (hfband : tsupport (𝓕 (f : ℝ → ℂ)) ⊆ Icc (-b) b)
    (hw : ∀ x, star (w x) = w x) (hf : ∀ x, star (f x) = f x) (hw₁ : (∫ x, w x) = 1) :
    (∀ᶠ L : ℝ in atTop, (fun ω => spatialPairLp P X w f L ω) =ᵐ[P]
      fun ω => (spatialPair w f L (X ω)).re) ∧
    Tendsto (spatialPairLp P X w f) atTop (𝓝 (Lp.const 2 P (pairReferenceValue f))) :=
  self_averaging_of_moments h2 w f hb hwband hfband hw hf hw₁ fun L hL hband =>
    pair_second_moment hX hs hu hm hl h2 h3 h4 w f L b B hL hwband hfband hband

theorem lattice_conditional_pair_mean (hX : Measurable X) (hs : Model.Stationary P X)
    (hu : Model.UnitIntensity P X) (hm : Model.LocalMoment P X 4)
    (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported)
    (h2 : Model.Matches P X 2) (h3 : Model.Matches P X 3) (h4 : Model.Matches P X 4)
    (w f : SchwartzMap ℝ ℂ) {b B : ℝ} (hb : b < 1/2)
    (hwband : tsupport (𝓕 (w : ℝ → ℂ)) ⊆ Icc (-B) B) (hfband : tsupport (𝓕 (f : ℝ → ℂ)) ⊆ Icc (-b) b)
    (hw : ∀ x, star (w x) = w x) (hf : ∀ x, star (f x) = f x) (hw₁ : (∫ x, w x) = 1)
    {E : Set Ω} (hE : MeasurableSet E) (hpos : 0 < P.real E) :
    Tendsto (fun L => (∫ ω in E, (spatialPair w f L (X ω)).re ∂P)/P.real E) atTop
      (𝓝 (pairReferenceValue f)) := by
  obtain ⟨hrep,hlim⟩ := lattice_pair_self_averaging hX hs hu hm hl h2 h3 h4 w f hb hwband hfband hw hf hw₁
  apply (conditional_mean_of_L2_limit hE hpos hlim).congr'
  filter_upwards [hrep] with L hr
  rw [integral_congr_ae (ae_restrict_of_ae hr)]

#print axioms lattice_conditional_pair_mean
#print axioms spatialPairLp
#print axioms self_averaging_of_moments
#print axioms lattice_pair_self_averaging
end Work2
