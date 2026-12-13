module

public import Work2.W8RobustGeometry
public import Work2.W8RobustTripleEnvelope
public import Work2.W8AnchorTest

@[expose] public section

/-! Counting near ordered pairs by distinct labelled triple witnesses.
An injection preserves both pair labels, so a single triple cannot pay for
two distinct ordered pairs. Nonnegative integration needs no interchange
of conditionally convergent sums. -/
noncomputable section
open MeasureTheory Set Classical
open scoped ENNReal
namespace Work2.W8
open Model

def nearPairsIn (C : Config) (R δ : ℝ) : Set (Fin 2 ↪ C.Label) :=
  {l | (l 0).1 ∈ closedWindow R ∧ (l 1).1 ∈ closedWindow R ∧ |(l 0).1-(l 1).1|<δ}

def nearWindowMass (C : Config) (R δ : ℝ) (v : ℝ→ℝ≥0∞) :=
  ∑' l : nearPairsIn C R δ, v ((l.1 0).1)*v ((l.1 1).1)

def triTest (v : ℝ→ℝ≥0∞) (z : ℝ × Coordinates 2) : ℝ≥0∞ :=
  v z.1*ENNReal.ofReal (tripleS (z.2 0) (z.2 1))

private theorem tripleS_meas : Measurable (fun z : Coordinates 2 => tripleS (z 0) (z 1)) := by
  unfold tripleS
  exact ((continuous_sineKernel.measurable.comp (measurable_pi_apply 0)).mul
    (continuous_sineKernel.measurable.comp (measurable_pi_apply 1))).mul
    (continuous_sineKernel.measurable.comp ((measurable_pi_apply 0).sub (measurable_pi_apply 1)))

private theorem triTest_meas {v : ℝ→ℝ≥0∞} (mv : Measurable v) : Measurable (triTest v) :=
  (mv.comp measurable_fst).mul (ENNReal.measurable_ofReal.comp (tripleS_meas.comp measurable_snd))

/-- Mixed windows count near pairs with their true two occurrence weights.
The third detection is paid for only once in the entire triple factorial sum. -/
theorem mixed_window_count (C : Config) {R δ : ℝ} (hR : 0<R) (hδ : 0<δ) (hd : δ≤1/16)
    (hC : C ∈ localGood R δ \ localAligned R δ) (v : ℝ → ℝ≥0∞) (mv : Measurable v)
    (hV : ∀ a, v a≤1) :
    nearWindowMass C R δ v ≤ ENNReal.ofReal (320*R^2) *
      ∫⁻ z, triTest v z ∂C.sampleAnchor 2 false := by
  let T := nearPairsIn C R δ
  let a (l : T) : windowLabel C R := ⟨l.1 0,l.2.1⟩
  let b (l : T) : windowLabel C R := ⟨l.1 1,l.2.2.1⟩
  have hAB (l : T) : a l≠b l := fun e => (by decide : (0:Fin 2)≠1) (l.1.injective (congrArg Subtype.val e))
  choose c hc0 hc1 hc using (fun l : T => mixed_configuration_witness C hR hδ hd hC (a l) (b l) (hAB l) l.2.2.2)
  let inj (l : T) : Fin 3 ↪ C.Label := ⟨![(a l).1,(b l).1,(c l).1],by
    intro i j h; fin_cases i <;> fin_cases j <;> try rfl
    · exact ((hAB l) (Subtype.ext h)).elim
    · exact (hc0 l (Subtype.ext h)).elim
    · exact ((hAB l).symm (Subtype.ext h)).elim
    · exact (hc1 l (Subtype.ext h)).elim
    · exact ((hc0 l).symm (Subtype.ext h)).elim
    · exact ((hc1 l).symm (Subtype.ext h)).elim⟩
  have hinj : Function.Injective inj := by
    intro l k e; apply Subtype.ext; apply Function.Embedding.ext; intro i; fin_cases i
    · exact congrArg (fun f : Fin 3 ↪ C.Label => f 0) e
    · exact congrArg (fun f : Fin 3 ↪ C.Label => f 1) e
  let F (m : Fin 3 ↪ C.Label) := triTest v (anchorChart (fun i => (m i).1))
  let s := ENNReal.ofReal (320*R^2)
  have hd0 : 0<320*R^2 := by positivity
  have hdom (l : T) : v ((l.1 0).1)*v ((l.1 1).1) ≤ s*F (inj l) := by
    let u := windowPos (a l)
    let w := windowPos (b l)
    let z := windowPos (c l)
    have H : 1/(320*R^2) < tripleS (w-u) (z-u) := by
      have H := hc l
      change 1/(320*R^2)<sineKernel (u-w)*sineKernel (z-u)*sineKernel (z-w) at H
      rw [tripleS,show w-u=-(u-w) by ring,sineKernel_neg,show -(u-w)-(z-u)=-(z-w) by ring,sineKernel_neg]
      exact H
    have H' : 1 ≤ s*ENNReal.ofReal (tripleS (w-u) (z-u)) := by
      rw [←ENNReal.ofReal_mul hd0.le,←ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by rw [div_lt_iff₀ hd0] at H; linarith)
    calc
      _ ≤ v u*1 := mul_le_mul_right (hV _) _
      _ ≤ v u*(s*ENNReal.ofReal (tripleS (w-u) (z-u))) := mul_le_mul_right H' _
      _ = _ := by change v u*(s*_) = s*(v u*_); ac_rfl
  rw [Config.sampleAnchor]
  simp only [Bool.false_eq_true,↓reduceIte,lintegral_sum_measure,lintegral_dirac' _ (triTest_meas mv)]
  change (∑' l : T, v ((l.1 0).1)*v ((l.1 1).1)) ≤ s*(∑' l,F l)
  rw [←ENNReal.tsum_mul_left]
  exact (ENNReal.tsum_le_tsum hdom).trans
    (ENNReal.tsum_comp_le_tsum_of_injective hinj (fun l => s * F l))

theorem mixed_window_expectation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω→Config}
    (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 3) {R δ : ℝ}
    (hR : 0<R) (hp : 0<δ) (hd : δ≤1/16) (v : ℝ→ℝ≥0∞) (mv : Measurable v) (hV : ∀ t,v t≤1) :
    (∫⁻ ω in X ⁻¹' (localGood R δ \ localAligned R δ), nearWindowMass (X ω) R δ v ∂P) ≤
      ENNReal.ofReal (320*R^2)*(∫⁻ t, v t)*
        ∫⁻ u, ENNReal.ofReal (tripleS (u 0) (u 1)) ∂factorialReduced P X 2 := by
  let E := X ⁻¹' (localGood R δ \ localAligned R δ)
  have me : MeasurableSet E := hX ((measurable_localGood R δ).diff (measurable_localAligned R δ))
  let g := triTest v
  have mg : Measurable g := triTest_meas mv
  have mK : Measurable (fun ω => (X ω).sampleAnchor 2 false) := (Config.measurable_sampleAnchor 2 false).comp hX
  let A ω := ∫⁻ z, g z ∂(X ω).sampleAnchor 2 false
  have mA : Measurable A := (Measure.measurable_lintegral mg).comp mK
  letI := tupleAnchorLaw_finiteOnCompacts hX 2 false hm
  letI : IsFiniteMeasureOnCompacts (factorialReduced P X 2) := finiteOnCompacts_unitSlice _
  calc
    _ ≤ ∫⁻ ω in E, ENNReal.ofReal (320*R^2)*A ω ∂P := lintegral_mono_ae
      ((ae_restrict_mem me).mono fun ω hω => mixed_window_count (X ω) hR hp hd hω v mv hV)
    _ ≤ ∫⁻ ω, ENNReal.ofReal (320*R^2)*A ω ∂P := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (320*R^2) * ∫⁻ z, g z ∂factorialAnchorLaw P X 2 := by
      rw [lintegral_const_mul _ mA, factorialAnchorLaw,tupleAnchorLaw,Measure.lintegral_bind mK.aemeasurable mg.aemeasurable]
    _ = _ := by
      rw [factorialAnchorLaw_eq_prod hX hs 2 hm,lintegral_prod (f:=g) mg.aemeasurable]
      have hmH : Measurable (fun u : Coordinates 2 => ENNReal.ofReal (tripleS (u 0) (u 1))) := ENNReal.measurable_ofReal.comp tripleS_meas
      simp only [g,triTest,lintegral_const_mul _ hmH,lintegral_mul_const _ mv,mul_assoc]

#print axioms mixed_window_count
#print axioms mixed_window_expectation
end Work2.W8
