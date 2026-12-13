module

public import W16ProcessSpec
public import Work2.PrintedPairMeasure
public import Work2.PrintedStability
public import Work2.PropositionOne
public import Work2.SelfAveragingGeneral
public import Work2.OrderThree

@[expose] public section

/-! Connect the process targets to the existing proofs at the level of
the mean measure, the topological support and actual occurrence sums. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Work2.W16.Process
open Model
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

theorem base_iff : baseline P X ↔ Measurable X ∧ Stationary P X ∧ UnitIntensity P X := by
  constructor
  · rintro ⟨hx,hs,hu⟩
    exact ⟨hx, fun t => (hs t).symm, (unitIntensity_iff_mean_volume hx).mpr hu⟩
  · rintro ⟨hx,hs,hu⟩
    exact ⟨hx, fun t => (hs t).symm, (unitIntensity_iff_mean_volume hx).mp hu⟩

theorem lattice_iff (C : Config) : halfTranslate C ↔ C.LatticeSupported := by
  rw [Config.latticeSupported_iff_arbitrary_translate]
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t,fun x hx => ht x ((C.occupied_iff_positive_open x).mp hx)⟩
  · rintro ⟨t,ht⟩
    exact ⟨t,fun x hx => ht x ((C.occupied_iff_positive_open x).mpr hx)⟩

theorem determinant_eq {n : ℕ} (x : Fin n → ℝ) :
    Matrix.det (fun i j : Fin n => S (x i - x j) : Fin n → Fin n → ℂ) = (sineDensity x : ℂ) :=
  (Complex.ofRealHom.map_det (fun i j : Fin n => S (x i-x j))).symm

theorem correlation_iff (n : ℕ) : correlation P X n ↔ Matches P X n := by
  simp only [correlation, determinant_eq]
  constructor
  · intro h F hF
    exact h F ⟨hF.1, fun _ hξ => hF.2 hξ⟩
  · intro h F hF
    exact h F ⟨hF.1, fun {_} hξ => hF.2 _ hξ⟩

theorem factorial_eq (hx : Measurable X) {A : Set ℝ} (hA : MeasurableSet A) :
    factorial P X A = (factorialPairReduced P X).real A := by
  rw [measureReal_def, factorialPairReduced_apply hx hA]
  rfl

theorem window_eq (M δ : ℝ) : defectWindow M δ = W8.defectSet M δ := by
  ext u
  have h : δ ≤ Metric.infDist u (Set.range fun j : ℤ => (j : ℝ)/2) ↔
      ¬W8.closeHalf δ u := by
    rw [← not_lt,Metric.infDist_lt_iff (Set.range_nonempty _)]
    simp [W8.closeHalf,Real.dist_eq]
  change (|u| ≤ M ∧ _) ↔ ¬W8.closeHalf δ u ∧ u ∈ Icc (-M) M
  rw [abs_le,h]
  exact and_comm

theorem through_matches {k : ℕ} (h : through P X k) (n : ℕ) (hn : 2 ≤ n)
    (hk : n ≤ k) : Matches P X n :=
  (correlation_iff n).mp (h n hn hk)

theorem theorem1_match (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Config) :
    Theorem1 P X := by
  intro h h4 hL hC
  obtain ⟨hx,hs,hu⟩ := base_iff.mp h
  obtain ⟨ha,hb⟩ := W8.printed_pair_measure hx hs hu
    ((localMoment_iff_bounded hx 4).mpr h4) (hL.mono fun _ hω => (lattice_iff _).mp hω)
    (through_matches hC 2 le_rfl (by decide)) (through_matches hC 3 (by decide) (by decide))
    (through_matches hC 4 (by decide) le_rfl)
  exact ⟨ha.mono fun _ hω => (Config.simple_iff_position_injective _).mp hω,
    (pairConclusion_iff_measure_eq hx).mpr hb⟩

theorem theorem2_match (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Config) :
    Theorem2 P X := by
  intro h h4 hC d hd M hM hD
  obtain ⟨hx,hs,hu⟩ := base_iff.mp h
  rw [window_eq, factorial_eq hx (W8.measurable_defectSet _ _), one_div M, one_div (M^2), ← inv_pow] at hD
  rw [factorial_eq hx measurableSet_Icc]
  have hq := W8.theorem_two_printed P X hx hs hu ((localMoment_iff_bounded hx 4).mpr h4)
    (through_matches hC 2 le_rfl (by decide)) (through_matches hC 3 (by decide) (by decide))
    (through_matches hC 4 (by decide) le_rfl) d M hd.1 hd.2 hM hD
  rw [show (200000000 : ℝ) = 2*10^8 by norm_num]
  exact hq

theorem corollary2_match (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Config) :
    Corollary2 P X := by
  intro h he hL h3 hC
  obtain ⟨hx,hs,hu⟩ := base_iff.mp h
  have ha := ergodic_half_lattice_simplicity hx hs he hu
    ((localMoment_iff_bounded hx 3).mpr h3) (hL.mono fun _ hω => (lattice_iff _).mp hω)
    (through_matches hC 2 le_rfl (by decide)) (through_matches hC 3 (by decide) le_rfl)
  exact ha.mono fun _ hω => (Config.simple_iff_position_injective _).mp hω

theorem proposition1_match : Proposition1 := by
  obtain ⟨μ,Y,hμ,hx,hs,hu,hm,hl,hb,h1,h2,h3,hc,hn⟩ := Suspension.proposition_one
  refine ⟨μ,Y,hμ,base_iff.mpr ⟨hx,hs,hu⟩,hl.mono (fun _ hw => (lattice_iff _).mpr hw),
    hb,?_,?_,?_⟩
  · intro n hn1 hn3
    apply (correlation_iff n).mpr
    interval_cases n
    · exact h1
    · exact h2
    · exact h3
  · rw [factorial_eq hx (measurableSet_singleton _), W8.collision_atom hx hs hu (hm 3) hl, hc]
  · exact fun ha => hn (ha.mono fun _ hw => (Config.simple_iff_position_injective _).mpr hw)

theorem lemma1_match (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Config) :
    Lemma1 P X := by
  intro h h3 hL hC
  obtain ⟨hx,hs,hu⟩ := base_iff.mp h
  have hh := half_lattice_confinement hx hs hu ((localMoment_iff_bounded hx 3).mpr h3)
    (hL.mono fun _ hw => (lattice_iff _).mp hw) ((correlation_iff 3).mp hC)
  have hω := ae_of_ae_map (Config.measurable_occupation.comp hx).aemeasurable hh
  exact hω.mono fun _ hg => ⟨hg.1,fun j k hj => hg.2 j k hj.ge⟩

theorem pairAverage_eq (w f : SchwartzMap ℝ ℂ) (L : ℝ) (hL : 0 < L) (C : Config) :
    pairAverage w f L C = (spatialPair w f L C).re := by
  rw [spatialPair, dite_eq_left hL]
  unfold Config.factorialSum pairAverage
  simp only [pairTestAt_apply]

theorem lemma2_match (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Config) :
    Lemma2 P X := by
  intro h h4 hC w f b B hb hf hw hw1 hfband hwband
  obtain ⟨hx,hs,hu⟩ := base_iff.mp h
  obtain ⟨hrep,hlim⟩ := pair_self_averaging hx hs hu ((localMoment_iff_bounded hx 4).mpr h4)
    (through_matches hC 2 le_rfl (by decide)) (through_matches hC 3 (by decide) (by decide))
    (through_matches hC 4 (by decide) le_rfl) w f hb hwband
    (hfband.trans Ioo_subset_Icc_self) (fun x => (hw x).1) (fun x => (hf x).1) hw1
  refine ⟨spatialPairLp P X w f,?_,hlim⟩
  filter_upwards [hrep,eventually_gt_atTop (0:ℝ)] with L hp hL
  simpa only [pairAverage_eq w f L hL] using hp

end Work2.W16.Process
