module

public import Work2.W10Bin
public import Work2.W10TranslatedMoment
public import Work2.W10ZetaOrder

@[expose] public section

/-! Combination of the deterministic gap transfer for actual ordered zeta
occurrences. The explicitly displayed arithmetic estimates are upstream proof
obligations. They are not axioms and this is not the RH-only Theorem 3. -/
noncomputable section
open Filter Finset
open scoped Topology
namespace Work2.Arithmetic
open Work2.W10

theorem same_height_iff_unfolded (a b : Occurrence) : a.height=b.height ↔ a.y=b.y :=
  ⟨fun he => congrArg unfolded he, fun he => phi_strict.injOn a.property.1.le b.property.1.le he⟩

theorem label_neighbors_iff (h : normalizedCounting) (i : ℕ) :
    ¬((ordinates h).neighbors 0 i).Nonempty ↔ multiplicity ((occurrenceOrder h i).height) = 1 := by
  let a := occurrenceOrder h i
  have ha : (ofLex a.val).2 < multiplicity a.height := a.property.2
  change ¬((ordinates h).neighbors 0 i).Nonempty ↔ multiplicity a.height = 1
  constructor
  · intro hn
    by_contra he
    have hm : 2≤multiplicity a.height := by omega
    let j : ℕ := if (ofLex a.val).2 = 0 then 1 else 0
    have hj : j < multiplicity a.height := by dsimp [j];split <;> omega
    have hne : (ofLex a.val).2 ≠ j := by dsimp [j];split <;> omega
    let b : Occurrence := ⟨toLex (a.height,j), a.property.1, hj⟩
    let k := (occurrenceOrder h).symm b
    have hk : occurrenceOrder h k = b := (occurrenceOrder h).apply_symm_apply _
    apply hn
    refine ⟨k,((ordinates h).mem_neighbors _ _ _).mpr ⟨?_,?_⟩⟩
    · intro hh
      have hb : a = b := (congrArg (occurrenceOrder h) hh).trans hk
      exact hne (congrArg (fun (z : Occurrence) => (ofLex z.val).2) hb)
    · change |(occurrenceOrder h k).y-a.y| ≤ 0
      rw [hk]
      change |a.y-a.y| ≤ 0
      simp
  · rintro hm ⟨j,hj⟩
    obtain ⟨hne,hxy⟩ := ((ordinates h).mem_neighbors _ _ _).mp hj
    let b := occurrenceOrder h j
    have he : b.y=a.y := by
      change |b.y-a.y|≤0 at hxy
      simpa [sub_eq_zero] using hxy
    have ht := (same_height_iff_unfolded b a).mpr he
    have hb : (ofLex b.val).2 < multiplicity a.height := ht ▸ b.property.2
    have hc : b=a := by
      apply Subtype.ext
      have he2 : (ofLex b.val).2 = (ofLex a.val).2 := by omega
      exact congrArg toLex (Prod.ext ht he2)
    exact hne ((occurrenceOrder h).injective hc.symm)

/-- Counts exactly analytic simple critical-line zeros above height one. -/
def simpleCountAboveOne (h : normalizedCounting) (T : ℝ) : ℕ :=
  (((ordinates h).prefixSites (phi T)).filter
    (fun i => multiplicity (occurrenceOrder h i).height=1)).card

theorem analytic_simple_eq (h : normalizedCounting) (T : ℝ) :
    simpleCountAboveOne h T = ((ordinates h).simple (phi T)).card := by
  unfold simpleCountAboveOne Ordinates.simple
  congr 1
  apply Finset.filter_congr
  intro i hi
  exact (label_neighbors_iff h i).symm

def MomentThree (Y : Ordinates) := ∃ C : ℝ, ∀ Z : ℝ, 1≤Z →
  (∫ u in (-Z)..Z, (Y.twoSidedCount u)^3) ≤ C*(Z+1)

def ArithmeticStability (Y : Ordinates) := ∀ d : ℝ, 0<d → d<1/2 →
  ∀ ε : ℝ, 0<ε → ∃ M δ η : ℝ, 0≤M ∧ 0<δ ∧ 0<η ∧
    ∀ᶠ V : ℝ in atTop, ε≤Y.shortDensity d V → η≤Y.defectDensity M δ V

def GapCondition (Y : Ordinates) :=
  ∀ τ : ℝ, 0<τ → Tendsto (Y.gapDensity τ) atTop (𝓝 0)

/-- Conditional application to the zeta labels themselves. -/
theorem zeta_gap_transfer (h : normalizedCounting) (hm : MomentThree (ordinates h))
    (hs : ArithmeticStability (ordinates h)) (hg : GapCondition (ordinates h)) :
    (∀ d : ℝ, 0<d → d<1/2 → Tendsto ((ordinates h).shortDensity d) atTop (𝓝 0)) ∧
    Tendsto (fun T => (simpleCountAboveOne h T:ℝ)/((ordinates h).prefixSites (phi T)).card) atTop (𝓝 1) ∧
    (∀ ell : ℝ, 0<ell → ell<1/2 →
      Tendsto (fun T => ((ordinates h).heightShort (fun i => (occurrenceOrder h i).height) 0 T ell:ℝ)
        /((ordinates h).prefixSites (phi T)).card) atTop (𝓝 0)) ∧
    (∀ M delta : ℝ, 1≤M → 0<delta → delta≤1/2 →
      Tendsto (fun T => (ordinates h).pZero (fun i => (occurrenceOrder h i).height) T M delta) atTop (𝓝 1)) := by
  let Y := ordinates h
  let γ := fun i => (occurrenceOrder h i).height
  have hγ (i : ℕ) : 1≤γ i := (occurrenceOrder h i).property.1.le
  have hu (i : ℕ) : Y.y i = phi (γ i) := rfl
  have hN := normalized_enumeration h
  have hshort (d : ℝ) (hd : 0<d) (hd' : d<1/2) := Y.short_tendsto_of_stability d
    (hs d hd hd') (Y.neighbor_budget hm) hg
  refine ⟨hshort,?_,?_,?_⟩
  · have ht := (Y.simplicity_of_short (1/4) (by norm_num) (hshort _ (by norm_num) (by norm_num)) hN).comp phi_infty
    simpa [analytic_simple_eq,Y,Function.comp_def] using ht
  · intro ell he he'
    obtain ⟨d,hd,hd'⟩ := exists_between he'
    have ht := Y.heightShort_zero γ hγ hu (fun _ => 0) ell d hd (hshort _ (he.trans hd) hd')
    have hh := ht.div (hN.comp phi_infty) (by norm_num)
    simp only [zero_div] at hh
    apply hh.congr'
    filter_upwards [phi_infty.eventually (eventually_gt_atTop 0)] with T hp
    exact div_div_div_cancel_right₀ hp.ne' _ _
  · intro M delta hM hd hd'
    exact Y.pZero_limit γ hγ hu hN M delta (3/8) hM hd (by linarith)
      (hshort _ (by norm_num) (by norm_num))

#print axioms label_neighbors_iff
#print axioms zeta_gap_transfer
end Work2.Arithmetic
