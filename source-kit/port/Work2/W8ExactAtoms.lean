module

public import Work2.W8ExactEvent
public import Work2.W8ExactMixture
public import Work2.W8AnchorDiagonal
public import Work2.OrderThree

@[expose] public section

/-! The conditional integral grid, confinement outside the event, and collision mass. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace Work2.W8
open Model Windows
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

theorem integer_gaps (hX : Measurable X) :
    ∀ᵐ x ∂factorialPairReduced (cond P (unitEvent X)) X, x ∈ range ((↑) : ℤ → ℝ) := by
  let G := range ((↑) : ℤ → ℝ)
  have hG : MeasurableSet G := (countable_range _).measurableSet
  change ∀ᵐ x ∂factorialPairReduced _ X, x ∈ G
  rw [ae_iff]
  change factorialPairReduced _ X Gᶜ = 0
  rw [factorialPairReduced_apply hX hG.compl]
  apply Eq.trans (lintegral_congr_ae (g := fun _ => 0) ?_) lintegral_zero
  filter_upwards [ae_cond_mem (μ:=P) (measurable_unitEvent hX)] with ω hω
  obtain ⟨u,hu⟩ := hω
  apply ENNReal.tsum_eq_zero.mpr
  intro l
  have h₀ := hu (l 0).1 (Nat.ne_of_gt (Nat.zero_lt_of_lt (l 0).2.isLt))
  have h₁ := hu (l 1).1 (Nat.ne_of_gt (Nat.zero_lt_of_lt (l 1).2.isLt))
  obtain ⟨j,hj⟩ := h₀
  obtain ⟨k,hk⟩ := h₁
  have hx : (l 1).1-(l 0).1 ∈ G := ⟨k-j, by rw [hk,hj]; push_cast; ring⟩
  simp [hx]

theorem integrate_cardinal (hX : Measurable X) (f : ℝ → ℂ)
    (h : ∀ k : ℤ, f k = if k=0 then 1 else 0) :
    (∫ x, f x ∂factorialPairReduced (cond P (unitEvent X)) X) =
      ((factorialPairReduced (cond P (unitEvent X)) X).real {0} : ℂ) := by
  let κ := factorialPairReduced (cond P (unitEvent X)) X
  have he : f =ᵐ[κ] ({0} : Set ℝ).indicator (fun _ => (1:ℂ)) := by
    filter_upwards [integer_gaps (P:=P) hX] with x hx
    obtain ⟨k,rfl⟩ := hx
    rw [h k]
    by_cases hk : k=0 <;> simp [hk,Set.indicator]
  rw [integral_congr_ae he, integral_indicator_const _ (measurableSet_singleton _),Complex.real_smul,mul_one]

private theorem injective_pos {C : Config} (hs : C.Simple) : Function.Injective (fun l : C.Label => l.1) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ he
  dsimp at he
  subst y
  have h : i=j := Fin.ext (by have hi := i.isLt; have hj := j.isLt; have := hs x; omega)
  subst j
  rfl

theorem off_event_simple (hX : Measurable X) (hs : Stationary P X) (hu : UnitIntensity P X)
    (hm : LocalMoment P X 3) (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported) (h₃ : Matches P X 3) :
    ∀ᵐ ω ∂P, ω ∉ unitEvent X → (X ω).Simple := by
  have hc := ae_of_ae_map (Config.measurable_occupation.comp hX).aemeasurable
    (half_lattice_confinement hX hs hu hm hl h₃)
  filter_upwards [hl,hc] with ω hw hc
  simp only [Function.comp_apply] at hc
  intro hout
  apply (Config.simple_iff_occupation _ hw).mpr
  intro i
  by_contra! hi
  apply hout
  apply (Config.unitSupported_iff_vacant _ hw).mpr
  by_cases he : i%2=0
  · left
    intro j hj
    exact hc.2 i j (by omega) (by omega)
  · right
    intro j hj
    exact hc.2 i j (by omega) (by omega)

theorem zero_atom_restrict (hX : Measurable X) {E : Set Ω} (hE : MeasurableSet E)
    (hclean : ∀ᵐ ω ∂P, ω ∉ E → (X ω).Simple) :
    factorialPairReduced P X {0} = factorialPairReduced (P.restrict E) X {0} := by
  rw [factorialPairReduced_apply hX (measurableSet_singleton _),
    factorialPairReduced_apply hX (measurableSet_singleton _), ← lintegral_indicator hE]
  apply lintegral_congr_ae
  filter_upwards [hclean] with ω hw
  by_cases h : ω ∈ E
  · simp [h]
  · rw [Set.indicator_of_notMem h]
    apply ENNReal.tsum_eq_zero.mpr
    intro l
    have hn : (l 1).1-(l 0).1 ≠ 0 := by
      intro he
      have eq := l.injective (injective_pos (hw h) (sub_eq_zero.mp he))
      exact (by decide : (1:Fin 2) ≠ 0) eq
    simp [hn]

theorem zero_atom_cond [IsFiniteMeasure P] (hX : Measurable X) {E : Set Ω} (hE : MeasurableSet E)
    (hclean : ∀ᵐ ω ∂P, ω ∉ E → (X ω).Simple) :
    (factorialPairReduced P X).real {0} = P.real E * (factorialPairReduced (cond P E) X).real {0} := by
  have h := zero_atom_restrict hX hE hclean
  rw [←mass_smul_cond hE] at h
  have he (r : ℝ≥0∞) (ν : Measure Ω) : factorialPairReduced (r • ν) X {0} = r * factorialPairReduced ν X {0} := by
    rw [factorialPairReduced_apply (P:=r • ν) hX (measurableSet_singleton _),
      lintegral_smul_measure,smul_eq_mul,factorialPairReduced_apply (P:=ν) hX (measurableSet_singleton _)]
  simp only [measureReal_def,h,he,ENNReal.toReal_mul]

theorem collision_atom [IsProbabilityMeasure P] (hX : Measurable X) (hs : Stationary P X)
    (hu : UnitIntensity P X) (hm : LocalMoment P X 3) (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported) :
    (factorialPairReduced P X).real {0} = collision (occupationLaw P X) := by
  let Q := occupationLaw P X
  letI : IsProbabilityMeasure Q := occupationLaw_probability hX
  let f (N : ℤ → ℕ) := (N 0:ℝ)
  have hf : Measurable f := (measurable_of_countable _).comp (measurable_pi_apply _)
  have h2 : MemLp f 2 Q := occupation_memLp_two hX hm 0
  have hfall : ∀ n : ℕ, (falling2 n:ℝ) = (n:ℝ)^2 - n := by
    intro n; cases n <;> simp [falling2,pow_two] <;> ring
  have hc : collision Q = 2*(∫ N, (f N)^2 ∂Q)-1 := by
    simp_rw [collision,hfall]
    rw [integral_sub h2.integrable_sq (h2.integrable one_le_two), occupation_expectation hX hu hl]
    ring
  have hN : Measurable (fun ω => (X ω).occupation) := Config.measurable_occupation.comp hX
  have hI := integral_map (μ:=P) hN.aemeasurable (hf.pow_const 2).aestronglyMeasurable
  change (∫ N, (f N)^2 ∂Q) = _ at hI
  have hLag : (∫⁻ ω, Config.lagCount (X ω).occupation 0 0 ∂P).toReal = ∫ N, (f N)^2 ∂Q := by
    rw [hI, ←integral_toReal]
    · apply integral_congr_ae
      exact ae_of_all _ (fun ω => by simp [Config.lagCount, f, sq,ENNReal.toReal_mul])
    · exact ((measurable_of_countable (fun n:ℕ => (n:ℝ≥0∞)*n)).comp ((measurable_pi_apply 0).comp hN)).aemeasurable
    · exact ae_of_all _ (fun ω => by unfold Config.lagCount; finiteness)
  have hraw : (reducedPairMeasure P X).real {0} = 2*(∫ N, (f N)^2 ∂Q) := by
    have hk : Measurable (fun ω => (X ω).rawPairMeasure) := Config.measurable_rawPairMeasure.comp hX
    rw [measureReal_def,reducedPairMeasure,Measure.bind_apply (measurableSet_singleton _) hk.aemeasurable]
    simp_rw [Config.rawPairMeasure_apply _ (measurableSet_singleton _)]
    rw [mean_rawPairs hX hs hl, tsum_eq_single (0:ℤ)]
    · simp [Config.gapIndicator,ENNReal.toReal_mul,hLag]
    · intro j hj
      simp [Config.gapIndicator, hj]
  letI := finiteOnCompacts_factorialPairReduced hX (hm.lower hX (show 2≤3 by decide))
  have hsplit := congrArg (fun μ : Measure ℝ => μ.real {0}) (reducedPairMeasure_diagonal (P:=P) hX)
  rw [processIntensity_eq_one hX hu, one_smul] at hsplit
  change (reducedPairMeasure P X).real {0} = (factorialPairReduced P X + Measure.dirac 0).real {0} at hsplit
  rw [measureReal_def (μ:=factorialPairReduced P X + _),Measure.add_apply,
    Measure.dirac_apply_of_mem (Set.mem_singleton _),ENNReal.toReal_add (measure_singleton_lt_top.ne) (by simp),
    ENNReal.toReal_one,←measureReal_def, hraw] at hsplit
  rw [show occupationLaw P X = Q from rfl,hc]
  linarith

#print axioms integer_gaps
#print axioms integrate_cardinal
#print axioms zero_atom_cond
#print axioms collision_atom
end Work2.W8
