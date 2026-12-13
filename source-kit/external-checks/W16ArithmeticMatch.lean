module

public import W16ArithmeticSpec
public import Work2.W12CountTotal
public import W14Spacing
public import W14Subsequence

@[expose] public section

/-! Exact finite identities and manuscript-facing arithmetic bridges. -/
noncomputable section
open Filter MeasureTheory Set Classical
open scoped Topology
namespace Work2.W16.Arith
open Work2.Arithmetic Work2.Arithmetic.CountBridge Work2.W10

theorem anchors_eq (h : normalizedCounting) (V : ℝ) :
    anchors h V = (ordinates h).prefixSites V := by
  apply Finset.filter_true_of_mem
  intro i hi
  exact ⟨(ordinates h).positive i, ((ordinates h).mem_prefix i V).mp hi⟩

theorem mem_partners (h : normalizedCounting) (i j : ℕ) (M : ℝ) (P : ℝ → Prop) :
    j ∈ partners h i M P ↔ i ≠ j ∧ |y h i - y h j| ≤ M ∧ P (y h i - y h j) := by
  rw [partners, Finset.mem_filter, Ordinates.mem_prefix]
  refine ⟨And.right, fun H => ⟨?_, H⟩⟩
  change y h j ≤ y h i + M
  linarith [(abs_le.mp H.2.1).1]

theorem short_eq (h : normalizedCounting) (d V : ℝ) :
    short h d V = fullShortDensity h d V := by
  have high (i : ℕ) : partners h i d (fun _ => True) = (ordinates h).neighbors d i := by
    ext j
    rw [mem_partners,Ordinates.mem_neighbors,abs_sub_comm,and_true]
    rfl
  unfold short pairDensity fullShortDensity lowPartnerCount Ordinates.shortCount
  dsimp only
  simp only [anchors_eq,high,Nat.cast_add]
  congr 4
  ext p
  simp only [Finset.mem_filter]
  rw [and_true, abs_sub_comm, abs_le]
  rfl

theorem defect_eq (h : normalizedCounting) (M δ V : ℝ) :
    defect h M δ V = fullDefectDensity h M δ V := by
  have rev (x z : ℝ) : halfDistance (x-z) = halfDist (z-x) := by
    rw [← neg_sub z x]
    exact halfDist_neg _
  have high (i : ℕ) : partners h i M (fun z => δ ≤ halfDistance z) =
      (ordinates h).defectPartners M δ i := by
    ext j
    rw [mem_partners, Ordinates.defectPartners, Finset.mem_filter, Ordinates.mem_neighbors,
      abs_sub_comm, and_assoc]
    rw [rev]
    rfl
  unfold defect pairDensity fullDefectDensity lowPartnerCount Ordinates.defectCount
  dsimp only
  simp only [anchors_eq,high,Nat.cast_add,← defectSet_eq]
  congr 4
  apply Finset.filter_congr
  intro p _
  rw [abs_sub_comm,rev]
  rfl

theorem stability_match : Stability := by
  intro rh d ε hd he
  obtain ⟨V₀,H⟩ := arithmetic_corollary_one rh d ε hd.1 hd.2 he
  refine ⟨V₀,?_⟩
  intro V hV hshort
  rw [short_eq] at hshort
  have z := H V hV hshort
  rw [defect_eq, defect_eq]
  have M : corollaryM ε = max 1 ((400000000/ε)^4) := by
    unfold corollaryM
    norm_num
  simpa only [M,Quantitative.radius,one_div,inv_pow] using z.symm

theorem subsequence_match : Subsequence := by
  intro rh V hv _ hD d hd
  simp only [Function.comp_def,short_eq]
  apply arithmetic_subsequence rh V hv _ hd.1 hd.2
  intro M δ hM hδ
  simpa only [Function.comp_def,defect_eq] using hD M δ hM hδ

theorem translated_match : Translated := by
  intro rh n hn F H
  let h := actual_normalizedCounting rh
  have ht : Tendsto (signedTest h F) atTop (𝓝 (sineTest F)) := by
    by_cases he : n = 1
    · subst n
      exact (lemma_three rh).2 F
    · exact (lemma_three rh).1 (by omega) F (H.resolve_left he)
  apply ht.congr
  intro V
  rw [integral_Icc_eq_integral_Ioc]
  simp only [signedTest,tupleSum,fullSignedLocation_eq]
  rfl

theorem gap_iff (h : normalizedCounting) : GapPremise h ↔ GapCondition (ordinates h) := by
  unfold GapPremise gaps
  simp only [anchors_eq]
  rfl

theorem mem_window (h : normalizedCounting) (a T : ℝ) (hT : 1 ≤ T) (i : ℕ) :
    i ∈ window h a T ↔ gamma h i ∈ Ioc a T := by
  rw [window,Finset.mem_filter]
  refine ⟨And.right,fun hi => ⟨?_,hi⟩⟩
  exact (mem_highPrefix h hT).mpr hi.2

theorem full_window (h : normalizedCounting) (T : ℝ) (hT : 1 ≤ T) :
    window h 0 T = (ordinates h).prefixSites (phi T) := by
  ext i
  rw [mem_window h _ _ hT]
  exact ⟨fun hi => (mem_highPrefix h hT).mpr hi.2, fun hi =>
    ⟨zero_lt_one.trans (occurrenceOrder h i).property.1,(mem_highPrefix h hT).mp hi⟩⟩

theorem count_eq (h : normalizedCounting) (T : ℝ) (hT : 1 ≤ T) :
    count h T = fullCount h T := by
  rw [count,full_window h T hT]
  rfl

/-- The denominator of ESH is the actual multiplicity-weighted strip sum
on the physical interval (0,T]. -/
theorem physical_count_match (rh : RiemannHypothesis) (T : ℝ) (hT : 1 ≤ T) :
    count (actual_normalizedCounting rh) T = Zeta23.Ncount 0 T := by
  let h := actual_normalizedCounting rh
  have hlow : low T = Finset.univ :=
    Finset.filter_true_of_mem (fun p _ => p.1.property.2.1.trans hT)
  have hhigh : ((ordinates h).prefixSites (phi T)).card = stripCount 1 T := by
    rw [← Fintype.card_coe, Fintype.card_congr (prefixEquiv h (phi T))]
    exact base_card_as_strip rh hT
  rw [count, hlow, Finset.card_univ, low_card_as_strip rh, full_window _ T hT,
    hhigh, stripCount_add rh le_rfl zero_le_one hT, stripCount_eq_Ncount]

theorem simples_eq (h : normalizedCounting) (T : ℝ) (hT : 1 ≤ T) :
    simples h T = fullSimple h T := by
  rw [simples,full_window h T hT]
  rfl

theorem esh_match (rh : RiemannHypothesis) (g : GapPremise (actual_normalizedCounting rh)) :
    EssentialSimplicity (actual_normalizedCounting rh) := by
  let h := actual_normalizedCounting rh
  obtain ⟨hs,hlim⟩ := theorem_three_esh rh ((gap_iff h).mp g)
  constructor
  · apply hs.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
    rw [count_eq _ T hT,simples_eq _ T hT]
  · apply hlim.congr
    intro ℓ
    apply Filter.limsup_congr
    filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
    rw [count_eq _ T hT]
    rfl

theorem origin_eq (h : normalizedCounting) (T M Δ : ℝ) :
    origin h T M Δ = (ordinates h).pZero (gamma h) T M Δ := by
  unfold origin Ordinates.pZero Ordinates.zeroBin
  dsimp only
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ext j
  simp only [Finset.mem_filter]
  rfl

theorem consequence_match : Consequence := by
  intro rh _ H
  let h := actual_normalizedCounting rh
  obtain ⟨hs,hb,_⟩ := theorem_three rh ((gap_iff h).mp H)
  refine ⟨?_,?_,esh_match rh H⟩
  · intro d hd
    exact (hs d hd.1 hd.2).congr (fun V => (short_eq h d V).symm)
  · intro Δ hΔ M hM
    exact (hb M Δ hM hΔ.1 hΔ.2).congr (fun T => (origin_eq h T M Δ).symm)

#print axioms physical_count_match
#print axioms short_eq
#print axioms defect_eq
#print axioms translated_match
#print axioms stability_match
#print axioms subsequence_match
#print axioms gap_iff
#print axioms esh_match
#print axioms consequence_match
end Work2.W16.Arith
