module

public import Work2.Occurrences
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Tactic

@[expose] public section

/-! The canonical multiplicity presentation is measurably equivalent to the
space of all Borel measures on the real line taking a finite natural-number
value on every bounded Borel set. No prior atomic decomposition is assumed. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Work2.Model

def IntegerLocallyFinite (μ : Measure ℝ) : Prop :=
  ∀ (a b : ℝ) (s : Set ℝ), MeasurableSet s → s ⊆ Icc a b → ∃ n : ℕ, μ s = n

abbrev CountingLawSpace := {μ : Measure ℝ // IntegerLocallyFinite μ}

theorem Config.countingMeasure_integer (C : Config) : IntegerLocallyFinite C.countingMeasure := by
  classical
  intro a b s hs hsub
  let t := (C.locallyFinite a b).toFinset.filter (· ∈ s)
  refine ⟨∑ x ∈ t, C.mult x, ?_⟩
  rw [Config.countingMeasure_apply _ hs]
  unfold Config.count
  rw [tsum_eq_sum (s:=t),Nat.cast_sum]
  · apply Finset.sum_congr rfl
    intro x hx;exact if_pos (Finset.mem_filter.mp hx).2
  · intro x hx
    by_cases hxs : x∈s
    · have hz : C.mult x=0 := by
        by_contra hn
        exact hx (Finset.mem_filter.mpr ⟨(C.locallyFinite a b).mem_toFinset.mpr ⟨hsub hxs,hn⟩,hxs⟩)
      simp [hxs,hz]
    · simp [hxs]

namespace IntegerLocallyFinite
variable {μ : Measure ℝ}

private theorem isLocallyFinite (h : IntegerLocallyFinite μ) : IsLocallyFiniteMeasure μ where
  finiteAtNhds x := by
    obtain ⟨n,hn⟩ := h (x-1) (x+1) _ measurableSet_Icc Subset.rfl
    exact ⟨Icc (x-1) (x+1),Icc_mem_nhds (by linarith) (by linarith),hn ▸ ENNReal.natCast_lt_top n⟩

theorem singleton_integer (h : IntegerLocallyFinite μ) (x : ℝ) : ∃ n : ℕ, μ {x} = n :=
  h x x {x} (measurableSet_singleton x) (by simp)

def multiplicity (h : IntegerLocallyFinite μ) (x : ℝ) : ℕ := (singleton_integer h x).choose

theorem singleton_eq (h : IntegerLocallyFinite μ) (x : ℝ) : μ {x} = h.multiplicity x :=
  by simpa only [multiplicity] using (singleton_integer h x).choose_spec

theorem finite_sites (h : IntegerLocallyFinite μ) (a b : ℝ) :
    {x | x ∈ Icc a b ∧ h.multiplicity x ≠ 0}.Finite := by
  classical
  obtain ⟨m,hm⟩ := h a b _ measurableSet_Icc Subset.rfl
  by_contra hinf
  obtain ⟨s,hs,hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (m+1)
  have hle : (s.card:ℝ≥0∞) ≤ μ (Icc a b) := calc
    (s.card:ℝ≥0∞) = ∑ _x ∈ s, (1:ℝ≥0∞) := by simp
    _ ≤ ∑ x ∈ s, μ {x} := Finset.sum_le_sum (fun x hx => by
      rw [singleton_eq h]
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (hs hx).2)
    _ = μ (s:Set ℝ) := sum_measure_singleton
    _ ≤ μ (Icc a b) := measure_mono (fun x hx => (hs hx).1)
  rw [hm,hcard] at hle
  exact Nat.not_succ_le_self m (by exact_mod_cast hle)

def configuration (h : IntegerLocallyFinite μ) : Config := ⟨h.multiplicity,h.finite_sites⟩

/-- Points of zero singleton mass have a null neighborhood. Second countability
turns this pointwise fact into one null set, even for an unbounded measure. -/
theorem complement_sites_null (h : IntegerLocallyFinite μ) :
    μ {x | h.multiplicity x ≠ 0}ᶜ = 0 := by
  letI := h.isLocallyFinite
  apply measure_null_of_locally_null
  intro x hx
  have hx0 : h.multiplicity x=0 := by simpa using hx
  have hx1 : μ {x} < 1 := by simp [h.singleton_eq,hx0]
  obtain ⟨u,hu,ho,hlt⟩ := ({x}:Set ℝ).exists_isOpen_lt_of_lt (μ:=μ) 1 hx1
  let v := u ∩ Ioo (x-1) (x+1)
  have hv : v ∈ 𝓝 x := inter_mem (ho.mem_nhds (hu (mem_singleton x))) (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨n,hn⟩ := h (x-1) (x+1) v (ho.measurableSet.inter measurableSet_Ioo)
    (inter_subset_right.trans Ioo_subset_Icc_self)
  have ht : (n:ℝ≥0∞)<1 := hn ▸ (measure_mono (inter_subset_left (s:=u) (t:=Ioo (x-1) (x+1)))).trans_lt hlt
  have : n=0 := by exact Nat.lt_one_iff.mp (by exact_mod_cast ht)
  exact ⟨v,mem_nhdsWithin_of_mem_nhds hv,by simp [hn,this]⟩

theorem configuration_measure (h : IntegerLocallyFinite μ) : h.configuration.countingMeasure = μ := by
  classical
  apply Measure.ext_of_Ioc
  intro a b hab
  let A := {x | h.multiplicity x ≠ 0}
  let t := (h.finite_sites a b).toFinset.filter (·∈Ioc a b)
  have ht : (t:Set ℝ) = Ioc a b ∩ A := by
    ext x
    simp only [t,Finset.mem_coe,Finset.mem_filter,Set.Finite.mem_toFinset,Set.mem_setOf_eq,
      Set.mem_inter_iff,A]
    exact ⟨fun q => ⟨q.2,q.1.2⟩,fun q => ⟨⟨Ioc_subset_Icc_self q.1,q.2⟩,q.1⟩⟩
  have ht' : μ (t:Set ℝ) = μ (Ioc a b) := by rw [ht,measure_inter_conull h.complement_sites_null]
  rw [Config.countingMeasure_apply _ measurableSet_Ioc,←ht',←sum_measure_singleton]
  unfold Config.count
  rw [tsum_eq_sum (s:=t)]
  · apply Finset.sum_congr rfl
    intro x hx
    rw [if_pos (Finset.mem_filter.mp hx).2,h.singleton_eq]
    rfl
  · intro x hx
    by_cases hx' : x∈Ioc a b
    · have hn : h.multiplicity x=0 := by
        by_contra hn
        apply hx
        change x∈(t:Set ℝ)
        rw [ht]
        exact ⟨hx',hn⟩
      simp [hx',configuration,hn]
    · simp [hx']

end IntegerLocallyFinite

/-- Measurable bijection onto all locally finite, integer-valued Borel measures,
with the usual evaluation sigma-algebra in both directions. -/
def configurationMeasureEquiv : Config ≃ᵐ CountingLawSpace where
  toFun C := ⟨C.countingMeasure,C.countingMeasure_integer⟩
  invFun μ := μ.property.configuration
  left_inv C := Config.countingMeasure_injective C.countingMeasure_integer.configuration_measure
  right_inv μ := Subtype.ext μ.property.configuration_measure
  measurable_toFun := Config.measurable_countingMeasure.subtype_mk
  measurable_invFun := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := hs
    change MeasurableSet ((fun μ : CountingLawSpace => μ.property.configuration.countingMeasure) ⁻¹' t)
    simpa only [IntegerLocallyFinite.configuration_measure] using
      (ht.preimage (measurable_subtype_coe (α:=Measure ℝ) (p:=IntegerLocallyFinite)))

theorem Config.measure_translate (C : Config) (t : ℝ) :
    (C.translate t).countingMeasure = C.countingMeasure.map (fun x => x+t) := by
  have hm : Measurable (fun x : ℝ => x+t) := measurable_id.add_const t
  ext s hs
  rw [Measure.map_apply hm hs,Config.countingMeasure_apply _ hs,Config.count_translate,
    Config.countingMeasure_apply _ (hm hs)]

/-- Decode an arbitrary measurable random measure into configurations, preserving
every sample measure. This formulation allows a different label set per sample. -/
theorem encode_random_measure {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → Measure ℝ)
    (hY : Measurable Y) (h : ∀ ω, IntegerLocallyFinite (Y ω)) :
    ∃ X : Ω → Config, Measurable X ∧ (∀ ω, (X ω).countingMeasure = Y ω) ∧
      ∀ ω t, ((X ω).translate t).countingMeasure = (Y ω).map (fun x => x+t) := by
  let Z : Ω → CountingLawSpace := fun ω => ⟨Y ω,h ω⟩
  refine ⟨fun ω => configurationMeasureEquiv.symm (Z ω),
    configurationMeasureEquiv.symm.measurable.comp hY.subtype_mk,
    fun ω => (h ω).configuration_measure, ?_⟩
  intro ω t
  rw [Config.measure_translate]
  exact congrArg (Measure.map (fun x => x+t)) (h ω).configuration_measure

/-- When local finiteness and integrality hold only almost surely, replace the
measure on a measurable null cover before decoding. -/
theorem encode_ae_random_measure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → Measure ℝ) (hY : Measurable Y) (h : ∀ᵐ ω ∂P, IntegerLocallyFinite (Y ω)) :
    ∃ X : Ω → Config, Measurable X ∧ (fun ω => (X ω).countingMeasure) =ᵐ[P] Y := by
  classical
  let s := {ω | ¬ IntegerLocallyFinite (Y ω)}
  let t := toMeasurable P s
  have ht : MeasurableSet t := measurableSet_toMeasurable _ _
  have hz : P t = 0 := (measure_toMeasurable s).trans (ae_iff.mp h)
  let Y' : Ω → Measure ℝ := t.piecewise (fun _ => 0) Y
  have hY' : Measurable Y' := Measurable.piecewise ht measurable_const hY
  have h' (ω : Ω) : IntegerLocallyFinite (Y' ω) := by
    by_cases hw : ω ∈ t
    · rw [show Y' ω = 0 by simp [Y',hw]]
      intro a b A _ _
      exact ⟨0,by simp⟩
    · rw [show Y' ω = Y ω by simp [Y',hw]]
      exact Classical.byContradiction (fun hf => hw (subset_toMeasurable P s hf))
  obtain ⟨X,hX,he,_⟩ := encode_random_measure Y' hY' h'
  refine ⟨X,hX,?_⟩
  have ht' : ∀ᵐ ω ∂P, ω∉t := by simpa [ae_iff] using hz
  filter_upwards [ht'] with ω hw
  simp [he,Y',hw]

theorem Config.onHalfLattice_iff_null (C : Config) (θ : ℝ) :
    C.OnHalfLattice θ ↔ C.countingMeasure (range (fun j : ℤ => θ+(j:ℝ)/2))ᶜ = 0 := by
  classical
  let G := range (fun j : ℤ => θ+(j:ℝ)/2)
  have hm : MeasurableSet G := (countable_range _).measurableSet
  constructor
  · intro h
    rw [C.countingMeasure_apply hm.compl]
    unfold Config.count
    apply ENNReal.tsum_eq_zero.mpr
    intro x
    by_cases hx : C.mult x=0
    · simp [hx]
    · obtain ⟨j,hj⟩ := h x hx
      have hG : x∈G := ⟨j,hj.symm⟩
      simp [hG]
  · intro h x hx
    apply Classical.byContradiction
    intro hno
    have hx' : x∈Gᶜ := by
      rintro ⟨j,hj⟩
      exact hno ⟨j,hj.symm⟩
    have hh := measure_mono_null (singleton_subset_iff.mpr hx') h
    rw [C.countingMeasure_apply (measurableSet_singleton x),C.count_singleton] at hh
    exact hx (by exact_mod_cast hh)

theorem Config.latticeSupported_iff_null (C : Config) :
    C.LatticeSupported ↔ ∃ θ : ℝ, C.countingMeasure (range (fun j : ℤ => θ+(j:ℝ)/2))ᶜ = 0 := by
  constructor
  · rintro ⟨θ,_,h⟩
    exact ⟨θ,(C.onHalfLattice_iff_null θ).mp h⟩
  · rintro ⟨θ,h⟩
    have ht := (C.onHalfLattice_iff_null θ).mpr h
    refine ⟨Int.fract (2*θ)/2,⟨div_nonneg (Int.fract_nonneg _) (by norm_num),by linarith [Int.fract_lt_one (2*θ)]⟩,?_⟩
    intro x hx
    obtain ⟨j,rfl⟩ := ht x hx
    refine ⟨⌊2*θ⌋+j,?_⟩
    rw [Int.cast_add]
    linarith [Int.floor_add_fract (2*θ)]

theorem Config.sameLaw_iff_measureLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X Y : Ω → Config} (hX : Measurable X) (hY : Measurable Y) :
    P.map X = P.map Y ↔ P.map (fun ω => (X ω).countingMeasure) =
      P.map (fun ω => (Y ω).countingMeasure) := by
  constructor
  · intro h
    simpa only [Measure.map_map Config.measurable_countingMeasure hX,
      Measure.map_map Config.measurable_countingMeasure hY,Function.comp_def]
      using congrArg (Measure.map Config.countingMeasure) h
  · intro h
    ext s hs
    obtain ⟨t,ht,rfl⟩ := hs
    have ht' := ht.preimage Config.measurable_countingMeasure
    have he := congrArg (fun Q : Measure (Measure ℝ) => Q t) h
    change (P.map (fun ω => (X ω).countingMeasure)) t =
      (P.map (fun ω => (Y ω).countingMeasure)) t at he
    have mX : Measurable (fun ω => (X ω).countingMeasure) := Config.measurable_countingMeasure.comp hX
    have mY : Measurable (fun ω => (Y ω).countingMeasure) := Config.measurable_countingMeasure.comp hY
    rw [Measure.map_apply mX ht,Measure.map_apply mY ht] at he
    rw [Measure.map_apply hX ht',Measure.map_apply hY ht']
    exact he

theorem stationary_iff_measure_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X : Ω → Config} (hX : Measurable X) :
    Stationary P X ↔ ∀ t : ℝ,
      P.map (fun ω => (X ω).countingMeasure.map (fun x => x+t)) =
        P.map (fun ω => (X ω).countingMeasure) := by
  unfold Stationary
  apply forall_congr'
  intro t
  simpa only [Function.comp_def,Config.measure_translate] using
    Config.sameLaw_iff_measureLaw P ((Config.measurable_translate t).comp hX) hX

#print axioms Config.sameLaw_iff_measureLaw
#print axioms stationary_iff_measure_law
#print axioms Config.onHalfLattice_iff_null
#print axioms Config.latticeSupported_iff_null
#print axioms encode_ae_random_measure
#print axioms Config.measure_translate
#print axioms encode_random_measure
#print axioms Config.countingMeasure_integer
#print axioms IntegerLocallyFinite.configuration_measure
#print axioms configurationMeasureEquiv
end Work2.Model
