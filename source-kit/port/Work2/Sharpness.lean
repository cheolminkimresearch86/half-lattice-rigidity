module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Tactic

@[expose] public section

/-! Countable component-selection probabilities and the diffuse coefficient identity in
Proposition 1. Odd distances are represented without a subtype by d = 2n + 1. -/
namespace Work2.Sharpness
open Real

noncomputable def triangleWeight (n : ℕ) : ℝ :=
  4 / (π ^ 2 * ((2 * n + 1 : ℕ) : ℝ) ^ 2)

noncomputable def dimerWeight (n : ℕ) : ℝ :=
  2 * triangleWeight n - (if n = 0 then 3 / 16 else 0) -
    (if n = 1 then 1 / 16 else 0)

theorem triangleWeight_hasSum : HasSum triangleWeight (1 / 2) := by
  let f : ℕ → ℝ := fun n => 1 / (n : ℝ)^2
  have h : HasSum f (π^2 / 6) := hasSum_zeta_two
  have he : HasSum (fun n => f (2*n)) ((1/4) * (π^2/6)) := by
    apply (h.mul_left (1/4)).congr_fun
    intro n
    simp [f, mul_pow]
    ring
  have ho : Summable (fun n => f (2*n+1)) :=
    h.summable.comp_injective (i := fun n => 2*n+1) (by intro a b hab; dsimp at hab; omega)
  have total := (he.even_add_odd ho.hasSum).unique h
  have hodd : HasSum (fun n => f (2*n+1)) (π^2/8) := by
    convert ho.hasSum using 1
    linarith
  have hp : π ≠ 0 := Real.pi_ne_zero
  convert hodd.mul_left (4 / π^2) using 1
  · funext n
    dsimp [triangleWeight, f]
    ring
  · field_simp
    ring

theorem dimerWeight_pos (n : ℕ) : 0 < dimerWeight n := by
  have hp : 0 < π ^ 2 := by positivity
  have hpi : π ^ 2 < 10 := by
    nlinarith [Real.pi_lt_d2, Real.pi_pos,
      mul_pos (sub_pos.mpr Real.pi_lt_d2) (add_pos Real.pi_pos (show (0:ℝ)<3.15 by norm_num))]
  rcases n with _ | n
  · norm_num [dimerWeight, triangleWeight]
    rw [← mul_div_assoc, lt_div_iff₀ hp]
    linarith
  · rcases n with _ | n
    · norm_num [dimerWeight, triangleWeight]
      rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
      linarith
    · simp [dimerWeight, triangleWeight]
      positivity

theorem dimerWeight_hasSum : HasSum dimerWeight (3/4) := by
  have h := (((triangleWeight_hasSum.mul_left 2).sub
    (hasSum_ite_eq (0:ℕ) (3/16 : ℝ))).sub (hasSum_ite_eq (1:ℕ) (1/16 : ℝ)))
  convert h using 1
  · rfl
  · norm_num

/-- The correction from C and B supplies the first and third odd harmonics. -/
theorem continuous_spectral_correction (x : ℝ) :
    (1 - cos (2*x)) + 2*(1/2 - 3/4*cos x + 1/2*cos (2*x) - 1/4*cos (3*x)) =
      3/2*(1 - cos x) + 1/2*(1-cos (3*x)) := by ring


abbrev Component := Fin 3 ⊕ ℕ

/-- Indices 0, 1 and 2 select C, B and P. The right summand selects J_(2n+1). -/
noncomputable def selectionWeight : Component → ℝ :=
  Sum.elim (fun i => if i = 1 then 2/16 else 1/16) dimerWeight

theorem selectionWeight_pos (c : Component) : 0 < selectionWeight c := by
  cases c with
  | inl i => fin_cases i <;> norm_num [selectionWeight]
  | inr n => exact dimerWeight_pos n

theorem selectionWeight_hasSum : HasSum selectionWeight 1 := by
  have h : HasSum (selectionWeight ∘ Sum.inl) (1/4 : ℝ) := by
    convert hasSum_fintype (selectionWeight ∘ Sum.inl) using 1
    norm_num [Fin.sum_univ_three, selectionWeight, show (2 : Fin 3) ≠ 1 by decide]
  convert h.sum dimerWeight_hasSum using 1
  norm_num

noncomputable def componentChoice : PMF Component :=
  ⟨fun t => ENNReal.ofReal (selectionWeight t), by
    convert (ENNReal.summable (f := fun t => ENNReal.ofReal (selectionWeight t))).hasSum using 1
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => (selectionWeight_pos t).le)
      selectionWeight_hasSum.summable, selectionWeight_hasSum.tsum_eq, ENNReal.ofReal_one]⟩

open MeasureTheory
open scoped ENNReal
abbrev Coins := ℤ → Fin 2

noncomputable def uniformPMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (by simp))

@[simp] theorem uniformPMF_apply (α : Type*) [Fintype α] [Nonempty α] (a : α) :
    uniformPMF α a = (Fintype.card α : ℝ≥0∞)⁻¹ := rfl

noncomputable def fairCoins : Measure Coins :=
  Measure.infinitePi (fun _ : ℤ => (Work2.Sharpness.uniformPMF (Fin 2)).toMeasure)

instance : IsProbabilityMeasure fairCoins := by unfold fairCoins; infer_instance

/-- Given the component and the discrete phase, every occupation evaluates at most one fair coin. -/
def readSite (c : Component) (phase : Fin 4) (j : ℤ) (coins : Coins) : ℕ :=
  let t := j - phase.val
  match c with
  | .inl i =>
    if i = 0 then
      if t % 2 = 0 ∧ coins (t / 4) = ((t % 4) / 2).toNat then 2 else 0
    else if i = 1 then
      if (coins (t / 4)).val = (t % 2).toNat then 1 else 0
    else if t % 2 = 0 then 1 else 0
  | .inr n =>
    if t % 2 = 0 then
      if coins (t / 2) = 0 then 1 else 0
    else
      if coins ((t - (2 * (n : ℤ) + 1)) / 2) = 1 then 1 else 0

theorem measurable_readSite (c : Component) (p : Fin 4) (j : ℤ) :
    Measurable (readSite c p j) := by
  cases c with
  | inl i =>
    have h : Measurable (fun z : Fin 2 =>
      if i = 0 then
        if (j-(p.val : ℤ)) % 2 = 0 ∧ z = (((j-p.val) % 4) / 2).toNat then 2 else 0
      else if i = 1 then if z.val = ((j-p.val) % 2).toNat then 1 else 0
      else if (j-p.val) % 2 = 0 then 1 else 0 : Fin 2 → ℕ) :=
        measurable_of_countable _
    exact h.comp (measurable_pi_apply _)
  | inr n =>
    unfold readSite
    dsimp only
    split
    · exact (measurable_of_countable (fun z : Fin 2 => if z = 0 then 1 else 0 : Fin 2 → ℕ)).comp
        (measurable_pi_apply _)
    · exact (measurable_of_countable (fun z : Fin 2 => if z = 1 then 1 else 0 : Fin 2 → ℕ)).comp
        (measurable_pi_apply _)

theorem readSite_le_two (c : Component) (p : Fin 4) (j : ℤ) (u : Coins) :
    readSite c p j u ≤ 2 := by
  cases c <;> simp only [readSite] <;> split_ifs <;> decide

instance : MeasurableSingletonClass Component := by
  constructor
  intro x
  exact measurableSet_sum_iff.mpr ⟨(Set.to_countable _).measurableSet, (Set.to_countable _).measurableSet⟩

abbrev SampleSpace := Coins × (Fin 4 × Component)

def sample (a : SampleSpace) (j : ℤ) := readSite a.2.2 a.2.1 j a.1

theorem measurable_sample : Measurable sample := by
  apply measurable_pi_lambda
  intro j
  apply measurable_from_prod_countable_left
  intro p
  exact measurable_readSite p.2 p.1 j

noncomputable def sourceLaw : Measure SampleSpace :=
  fairCoins.prod ((Work2.Sharpness.uniformPMF (Fin 4)).toMeasure.prod componentChoice.toMeasure)

instance : IsProbabilityMeasure sourceLaw := by unfold sourceLaw; infer_instance

/-- The countable mixture of the four types of lattice occupations, before suspension. -/
noncomputable def latticeLaw : Measure (ℤ → ℕ) := sourceLaw.map sample

instance : IsProbabilityMeasure latticeLaw := by
  exact by unfold latticeLaw; infer_instance


private def cylinder (k : ℤ) (b : Fin 2) : Set Coins := {u | u k = b}

private theorem cylinder_measurable (k : ℤ) (b : Fin 2) : MeasurableSet (cylinder k b) :=
  measurableSet_eq_fun (measurable_pi_apply k) measurable_const

private theorem fairCoins_cylinder (k : ℤ) (b : Fin 2) :
    fairCoins (cylinder k b) = 1/2 := by
  have h : cylinder k b = Set.pi (↑({k} : Finset ℤ)) (fun _ => {b}) := by
    ext z
    simp [Set.pi, cylinder]
  rw [h, fairCoins, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton b)]
  simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

private def doubleRect (k : ℤ) (b : Fin 2) (p : Fin 4) : Set SampleSpace :=
  cylinder k b ×ˢ ({p} ×ˢ {Sum.inl (0 : Fin 3)})

private theorem doubleRect_measure (k : ℤ) (b : Fin 2) (p : Fin 4) :
    sourceLaw (doubleRect k b p) = 1/128 := by
  simp only [sourceLaw, doubleRect, Measure.prod_prod, fairCoins_cylinder,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), Work2.Sharpness.uniformPMF_apply,
    Fintype.card_fin]
  change (1 / 2 : ENNReal) * ((4 : ENNReal)⁻¹ * ENNReal.ofReal (selectionWeight (Sum.inl 0))) = _
  apply (ENNReal.toReal_eq_toReal_iff' _ _).mp
  rotate_left
  · exact ENNReal.mul_ne_top (by norm_num [div_eq_mul_inv, ENNReal.inv_ne_top])
      (ENNReal.mul_ne_top (by norm_num [ENNReal.inv_ne_top]) ENNReal.ofReal_ne_top)
  · norm_num [div_eq_mul_inv, ENNReal.inv_ne_top]
  norm_num [selectionWeight, show (0:Fin 3) ≠ 1 by decide, ENNReal.toReal_mul]

private theorem double_event :
    sample ⁻¹' {N | N 0 = 2} = doubleRect 0 0 0 ∪ doubleRect (-1) 1 2 := by
  ext ⟨u, p, c⟩
  cases c with
  | inl i =>
    fin_cases i <;> fin_cases p <;>
      norm_num [sample, readSite, doubleRect, cylinder, Set.mem_prod, Set.mem_union]
    all_goals try split_ifs
    all_goals try simp_all (config := { decide := true })
    all_goals exact Fin.val_inj (a := u (-1)) (b := (1 : Fin 2))
  | inr n =>
    fin_cases p <;>
      norm_num [sample, readSite, doubleRect, cylinder, Set.mem_prod, Set.mem_union]
    all_goals try split_ifs
    all_goals try simp_all (config := { decide := true })

/-- A specified physical half-lattice site carries two occurrences with probability 1/64. -/
theorem double_at_zero : latticeLaw {N | N 0 = 2} = 1/64 := by
  have hm : MeasurableSet {N : ℤ → ℕ | N 0 = 2}  := by
    change MeasurableSet ((fun N : ℤ → ℕ => N 0) ⁻¹' ({2} : Set ℕ))
    exact (measurableSet_singleton (2 : ℕ)).preimage (measurable_pi_apply _)
  have hd : Disjoint (doubleRect 0 0 0) (doubleRect (-1) 1 2) := by
    apply Set.disjoint_prod.mpr
    right
    apply Set.disjoint_prod.mpr
    left
    simp
  rw [latticeLaw, Measure.map_apply measurable_sample hm, double_event,
    measure_union hd ((cylinder_measurable _ _).prod
      ((measurableSet_singleton _).prod (measurableSet_singleton _))),
    doubleRect_measure, doubleRect_measure]
  have h : (1 / 128 : ENNReal) ≠ ⊤ := by norm_num [div_eq_mul_inv, ENNReal.inv_ne_top]
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨h, h⟩)
    (by norm_num [div_eq_mul_inv, ENNReal.inv_ne_top])).mp
  rw [ENNReal.toReal_add h h]
  norm_num

theorem lattice_sites_bounded : ∀ᵐ N ∂latticeLaw, ∀ j, N j ≤ 2 := by
  apply ae_map_iff measurable_sample.aemeasurable ?_ |>.mpr
  · exact Filter.Eventually.of_forall (fun a j => readSite_le_two _ _ j _)
  · simpa only [Set.setOf_forall] using MeasurableSet.iInter (fun j : ℤ =>
      (show MeasurableSet {N : ℤ → ℕ | N j ≤ 2} from measurableSet_le (measurable_pi_apply j) measurable_const))

/-- Two physical sites per unit length and two ordered distinct pairs per double site. -/
theorem ordered_collision_intensity :
    2 * (∫ N, ((N 0 * (N 0 - 1) : ℕ) : ℝ) ∂latticeLaw) = 1/16 := by
  have hm : MeasurableSet {N : ℤ → ℕ | N 0 = 2}  := by
    change MeasurableSet ((fun N : ℤ → ℕ => N 0) ⁻¹' ({2} : Set ℕ))
    exact (measurableSet_singleton (2 : ℕ)).preimage (measurable_pi_apply _)
  have he : (fun N : ℤ → ℕ => ((N 0 * (N 0 - 1) : ℕ) : ℝ)) =ᵐ[latticeLaw]
      ({N | N 0 = 2} : Set (ℤ → ℕ)).indicator (fun _ => (2 : ℝ)) := by
    filter_upwards [lattice_sites_bounded] with N hN
    have h := hN 0
    by_cases h₂ : N 0 = 2
    · simp [h₂]
    · have hx : N 0 = 0 ∨ N 0 = 1 := by omega
      rcases hx with ha | ha <;> simp [ha]
  rw [integral_congr_ae he, integral_indicator_const _ hm, Measure.real, double_at_zero]
  norm_num


private def occupations (c : Component) (p : Fin 4) (u : Coins) (j : ℤ) :=
  readSite c p j u

private theorem measurable_occupations (c : Component) (p : Fin 4) :
    Measurable (occupations c p) :=
  Measurable.of_eval (fun j => measurable_readSite c p j)

private def advance (N : ℤ → ℕ) (j : ℤ) := N (j+1)
private theorem measurable_advance : Measurable advance :=
  Measurable.of_eval (fun j => measurable_pi_apply (j+1))

private def shiftCoins (k : ℤ) (u : Coins) (j : ℤ) := u (j+k)

private theorem shiftCoins_preserving (k : ℤ) :
    MeasurePreserving (shiftCoins k) fairCoins fairCoins := by
  constructor
  · exact Measurable.of_eval (fun j => measurable_pi_apply (j+k))
  · convert Measure.infinitePi_map_piCongrLeft (fun _ : ℤ => (Work2.Sharpness.uniformPMF (Fin 2)).toMeasure)
      (Equiv.addRight k).symm using 1
    · congr 1
      funext u j
      simp [shiftCoins, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    · rfl

private def blockShift : Component → ℤ := Sum.elim (fun _ => 1) (fun _ => 2)

private theorem wrap (c : Component) (u : Coins) :
    advance (occupations c 0 u) = occupations c 3 (shiftCoins (blockShift c) u) := by
  ext j
  have h4 : (j-3)/4+1 = (j+1)/4 := by omega
  have h2 : (j-3)/2+2 = (j+1)/2 := by omega
  have hp4 : (j-3)%4 = (j+1)%4 := by omega
  have hp2 : (j-3)%2 = (j+1)%2 := by omega
  have hthree : ((3 : Fin 4).val : ℤ) = 3 := rfl
  cases c with
  | inl i => simp [hthree, occupations, advance, readSite, shiftCoins, blockShift, h4, h2, hp4, hp2]
  | inr n =>
    have hd : ((j-3) - (2*(n:ℤ)+1))/2 + 2 = ((j+1) - (2*(n:ℤ)+1))/2 := by omega
    simp [hthree, occupations, advance, readSite, shiftCoins, blockShift, h2, hp2, hd]

private theorem no_wrap (c : Component) (p : Fin 4) (u : Coins) (hp : p ≠ 0) :
    advance (occupations c p u) = occupations c (p-1) u := by
  ext j
  have h : j+1 - (p.val : ℤ) = j - ((p-1).val : ℤ) := by
    have hh : (↑((p-1).val) : ℤ) = (p.val : ℤ) - 1 := by
      fin_cases p <;> first | exact False.elim (hp rfl) | decide
    omega
  cases c <;> simp only [advance, occupations, readSite, h]

private noncomputable def probGiven (c : Component) (p : Fin 4) (A : Set (ℤ → ℕ)) :=
  fairCoins (occupations c p ⁻¹' A)

private theorem probGiven_advance (c : Component) (p : Fin 4) {A : Set (ℤ → ℕ)}
    (hA : MeasurableSet A) :
    probGiven c p (advance ⁻¹' A) = probGiven c (p-1) A := by
  by_cases hp : p = 0
  · subst p
    have hshift := (shiftCoins_preserving (blockShift c)).measure_preimage
      (hA.preimage (measurable_occupations c 3)).nullMeasurableSet
    change fairCoins (occupations c 0 ⁻¹' (advance ⁻¹' A)) = fairCoins (occupations c 3 ⁻¹' A)
    rw [← hshift]
    apply congrArg fairCoins
    ext u
    change advance (occupations c 0 u) ∈ A ↔ occupations c 3 (shiftCoins (blockShift c) u) ∈ A
    rw [wrap]
  · unfold probGiven
    congr 1
    ext u
    change advance (occupations c p u) ∈ A ↔ occupations c (p-1) u ∈ A
    rw [no_wrap c p u hp]

private theorem mixIntegral (A : Set (ℤ → ℕ)) (hA : MeasurableSet A) :
    latticeLaw A = ∫⁻ c, ∑ p : Fin 4, probGiven c p A * (4 : ENNReal)⁻¹ ∂componentChoice.toMeasure := by
  rw [latticeLaw, Measure.map_apply measurable_sample hA, sourceLaw, Measure.prod_apply_symm
    (hA.preimage measurable_sample), lintegral_prod_symm' _ (measurable_of_countable _)]
  apply lintegral_congr
  intro c
  rw [lintegral_fintype]
  simp [probGiven, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    Work2.Sharpness.uniformPMF_apply]
  rfl

/-- One-site shift invariance of the actual countable mixture of occupation laws. -/
theorem latticeLaw_one_shift :
    MeasurePreserving (fun N : ℤ → ℕ => fun j => N (j+1)) latticeLaw latticeLaw := by
  refine ⟨measurable_advance, ?_⟩
  ext A hA
  change (latticeLaw.map advance) A = latticeLaw A
  rw [Measure.map_apply measurable_advance hA, mixIntegral _ (hA.preimage measurable_advance), mixIntegral _ hA]
  apply lintegral_congr
  intro c
  simp_rw [probGiven_advance _ _ hA]
  exact (Equiv.subRight (1 : Fin 4)).sum_comp (fun p => probGiven c p A * (4:ENNReal)⁻¹)

/-- The product measure has the uniform marginal at each coin coordinate. -/
private theorem coin_marginal (k : ℤ) :
    fairCoins.map (fun u => u k) = (Work2.Sharpness.uniformPMF (Fin 2)).toMeasure := by
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton b),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  change fairCoins (cylinder k b) = _
  simpa [Work2.Sharpness.uniformPMF_apply] using fairCoins_cylinder k b

private def selectedCoin (c : Component) (p : Fin 4) (j : ℤ) : ℤ :=
  let t := j-p.val
  match c with
  | .inl _ => t / 4
  | .inr n => if t % 2 = 0 then t / 2 else (t - (2 * (n : ℤ) + 1)) / 2

private theorem readSite_marginal (c : Component) (p : Fin 4) (j : ℤ) :
    (∫ u, (readSite c p j u : ℝ) ∂fairCoins) =
      ∑ b : Fin 2, (1/2 : ℝ) * readSite c p j (fun _ => b) := by
  let k := selectedCoin c p j
  let f : Fin 2 → ℝ := fun b => readSite c p j (fun _ => b)
  have h : (fun u => (readSite c p j u : ℝ)) = (fun u : Coins => f (u k)) := by
    funext u
    cases c with
    | inl i => rfl
    | inr n => by_cases h : (j-p.val) % 2 = 0 <;> simp [k, f, selectedCoin, readSite, h]
  rw [h, ← integral_map (measurable_pi_apply k).aemeasurable
    ((measurable_of_countable f).aestronglyMeasurable), coin_marginal]
  rw [integral_fintype]
  · simp [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      Work2.Sharpness.uniformPMF_apply, f, smul_eq_mul]
  · exact (integrable_const (μ := (Work2.Sharpness.uniformPMF (Fin 2)).toMeasure) (2 : ℝ)).mono'
      ((measurable_of_countable f).aestronglyMeasurable) (Filter.Eventually.of_forall (fun b => by
        simp [f, abs_of_nonneg]
        exact_mod_cast readSite_le_two c p j (fun _ => b)))

private theorem phase_coin_mean (c : Component) :
    ∑ p : Fin 4, (1/4 : ℝ) * ∑ b : Fin 2, (1/2 : ℝ) * readSite c p 0 (fun _ => b) = 1/2 := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_two]
  cases c with
  | inl i =>
    fin_cases i <;> norm_num [readSite, show ((3 : Fin 4).val : ℤ) = 3 by rfl,
      show (1:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 0 by decide,
      show (2:Fin 3) ≠ 1 by decide, show (0:Fin 2) ≠ 1 by decide, show (1:Fin 2) ≠ 0 by decide]
  | inr n =>
    norm_num [Fin.sum_univ_four, Fin.sum_univ_two, readSite, show ((3 : Fin 4).val : ℤ) = 3 by rfl, show (0:Fin 2) ≠ 1 by decide,
      show (1:Fin 2) ≠ 0 by decide]

theorem occupation_mean : (∫ N, (N 0 : ℝ) ∂latticeLaw) = 1/2 := by
  let f : SampleSpace → ℝ := fun a => sample a 0
  have heval : Measurable (fun N : ℤ → ℕ => (N 0 : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurable_pi_apply 0)
  have hf : Integrable f sourceLaw := (integrable_const (μ:=sourceLaw) (2:ℝ)).mono'
    (heval.comp measurable_sample).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun a => by
      simp [f, abs_of_nonneg]
      exact_mod_cast readSite_le_two _ _ 0 _))
  rw [latticeLaw, integral_map measurable_sample.aemeasurable
    heval.aestronglyMeasurable]
  change ∫ a, f a ∂sourceLaw = _
  rw [sourceLaw, integral_prod_symm _ hf, integral_prod_symm _ hf.integral_prod_right]
  trans (∫ _ : Component, (1/2 : ℝ) ∂componentChoice.toMeasure)
  · apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro c
    dsimp only
    rw [integral_fintype]
    · simpa [f, sample, readSite_marginal, Measure.real, PMF.toMeasure_apply_singleton _ _
        (measurableSet_singleton _), Work2.Sharpness.uniformPMF_apply, smul_eq_mul] using phase_coin_mean c
    · apply Integrable.of_finite
  · simp

private def advanceEquiv : (ℤ → ℕ) ≃ᵐ (ℤ → ℕ) where
  toFun N j := N (j + 1)
  invFun N j := N (j - 1)
  left_inv N := by funext j; simp
  right_inv N := by funext j; simp
  measurable_toFun := measurable_advance
  measurable_invFun := Measurable.of_eval (fun j => measurable_pi_apply (j-1))

theorem latticeLaw_shift (k : ℤ) :
    MeasurePreserving (fun N : ℤ → ℕ => fun j => N (j+k)) latticeLaw latticeLaw := by
  refine Int.induction_on k ?_ ?_ ?_
  · convert MeasurePreserving.id latticeLaw using 1
    funext N j
    simp
  · intro n ih
    convert ih.comp latticeLaw_one_shift using 1
    funext N j
    change N (j + (n+1)) = N ((j+n)+1)
    congr 1
    omega
  · intro n ih
    have hinv := MeasurePreserving.symm advanceEquiv latticeLaw_one_shift
    convert ih.comp hinv using 1
    funext N j
    change N (j + (-(n:ℤ)-1)) = N ((j + -(n:ℤ))-1)
    congr 1
    omega

end Work2.Sharpness
