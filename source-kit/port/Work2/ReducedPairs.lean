module

public import Work2.PairMeasurability
public import Work2.Cells
public import Work2.Pair

@[expose] public section

/-! The interval [0,1) contains exactly the two candidate anchoring sites 0 and 1.
Taking expectations counts their equal contributions to every Borel gap set. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace Work2.Model

namespace Config

theorem lintegral_lattice (C : Config) {θ : ℝ} (hθ : θ ∈ Ico 0 (1/2:ℝ))
    (hs : C.OnHalfLattice θ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ x, f x ∂C.countingMeasure) =
    ∑' j : ℤ, (C.occupation j : ℝ≥0∞) * f (θ+(j:ℝ)/2) := by
  rw [lintegral_countingMeasure, ENNReal.tsum_sigma']
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let site (j : ℤ) := θ+(j:ℝ)/2
  have hi : Function.Injective site := by
    intro i j h
    have : (i:ℝ) = (j:ℝ) := by dsimp [site] at h; linarith
    exact_mod_cast this
  simp only [occupation_eq_mult C hθ hs]
  symm
  apply hi.tsum_eq (f := fun x : ℝ => (C.mult x : ℝ≥0∞) * f x)
  intro x hx
  have hpos : C.mult x ≠ 0 := by
    intro hz
    exact hx (by simp [hz])
  obtain ⟨j, hj⟩ := hs x hpos
  exact ⟨j, hj.symm⟩

theorem site_mem_anchor {θ : ℝ} (hθ : θ ∈ Ico 0 (1/2:ℝ)) (i : ℤ) :
    θ+(i:ℝ)/2 ∈ Ico (0:ℝ) 1 ↔ i = 0 ∨ i = 1 := by
  obtain ⟨ha,hb⟩ := hθ
  constructor
  · intro ⟨hl,hu⟩
    have h₁ : (-1:ℝ) < (i:ℝ) := by linarith
    have h₂ : (i:ℝ) < 2 := by linarith
    have ha' : (-1:ℤ) < i := by exact_mod_cast h₁
    have hb' : i < 2 := by exact_mod_cast h₂
    omega
  · rintro (rfl|rfl) <;> constructor <;> push_cast <;> linarith

open Classical in
def gapIndicator (s : Set ℝ) (j : ℤ) : ℝ≥0∞ := if (j:ℝ)/2 ∈ s then 1 else 0

def lagCount (N : ℤ → ℕ) (i j : ℤ) : ℝ≥0∞ := (N i : ℝ≥0∞) * N (i+j)

theorem rawPairs_lattice (C : Config) (hl : C.LatticeSupported) (s : Set ℝ) :
    C.rawPairs s = ∑' j : ℤ, gapIndicator s j *
      (lagCount C.occupation 0 j + lagCount C.occupation 1 j) := by
  classical
  obtain ⟨θ,hθ,hs⟩ := hl
  let site (i : ℤ) := θ+(i:ℝ)/2
  let inner (i : ℤ) (y : ℝ) := (Ico (0:ℝ) 1).indicator
    (fun u => s.indicator (fun _ => (1:ℝ≥0∞)) (y-u)) (site i)
  let term (i : ℤ) := (C.occupation i : ℝ≥0∞) * ∫⁻ y, inner i y ∂C.countingMeasure
  have yes (i : ℤ) (hi : i = 0 ∨ i = 1) :
      term i = ∑' j, gapIndicator s j * lagCount C.occupation i j := by
    have hA := (site_mem_anchor hθ i).2 hi
    unfold term
    rw [lintegral_lattice C hθ hs, ← (Equiv.addRight i).tsum_eq
      (fun k : ℤ => (C.occupation k : ℝ≥0∞) * inner i (site k))]
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro j
    change (C.occupation i : ℝ≥0∞) * (C.occupation (j+i) * inner i (site (j+i))) = _
    have hsub : site (j+i) - site i = (j:ℝ)/2 := by dsimp [site]; push_cast; ring
    change site i ∈ Ico (0:ℝ) 1 at hA
    dsimp only [inner]
    rw [indicator_of_mem hA, hsub]
    by_cases hj : (j:ℝ)/2 ∈ s
    · simp [gapIndicator, lagCount, hj, add_comm i j]
    · simp [gapIndicator, lagCount, hj]
  have no (i : ℤ) (hi : i ≠ 0 ∧ i ≠ 1) : term i = 0 := by
    have hA : site i ∉ Ico (0:ℝ) 1 := (site_mem_anchor hθ i).not.mpr (not_or.mpr hi)
    simp [term, inner, indicator_of_notMem hA]
  rw [rawPairs_eq_integral, lintegral_lattice C hθ hs]
  change ∑' i : ℤ, term i = _
  rw [tsum_eq_sum (s := ({0,1}: Finset ℤ))]
  · simp only [Finset.mem_singleton, zero_ne_one, not_false_eq_true, Finset.sum_insert,
      Finset.sum_singleton, yes 0 (Or.inl rfl), yes 1 (Or.inr rfl), mul_add, ENNReal.tsum_add]
  · intro i hi
    exact no i (by simpa using hi)

end Config

open Config

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

theorem mean_rawPairs (hX : Measurable X) (hstat : Stationary P X)
    (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported) (s : Set ℝ) :
    (∫⁻ ω, (X ω).rawPairs s ∂P) =
    ∑' j : ℤ, gapIndicator s j * (2 * ∫⁻ ω, lagCount (X ω).occupation 0 j ∂P) := by
  have castMeas : Measurable (fun k : ℕ => (k : ℝ≥0∞)) := measurable_of_countable _
  have hm (i j : ℤ) : Measurable (fun N : ℤ → ℕ => lagCount N i j) :=
    (castMeas.comp (measurable_pi_apply i)).mul
      (castMeas.comp (measurable_pi_apply (i+j)))
  have hN : Measurable (fun ω => (X ω).occupation) := measurable_occupation.comp hX
  have hsh : Measurable (fun ω (i:ℤ) => (X ω).occupation (i-(-1))) :=
    Measurable.of_eval (fun i => (measurable_pi_apply (i-(-1:ℤ))).comp hN)
  have eq (j : ℤ) : (∫⁻ ω, lagCount (X ω).occupation 1 j ∂P) =
      ∫⁻ ω, lagCount (X ω).occupation 0 j ∂P := by
    have h := occupation_stationary hX hstat (-1)
    have e := congrArg (fun μ : Measure (ℤ → ℕ) => ∫⁻ N, lagCount N 0 j ∂μ) h
    try dsimp only at e
    rw [lintegral_map (hm 0 j) hsh, lintegral_map (hm 0 j) hN] at e
    simpa [lagCount, add_comm j 1] using e
  rw [lintegral_congr_ae (hl.mono fun ω h => rawPairs_lattice _ h s)]
  rw [lintegral_tsum (f := fun j ω => gapIndicator s j * (lagCount (X ω).occupation 0 j + lagCount (X ω).occupation 1 j)) (fun j => (measurable_const.mul
    (((hm 0 j).comp hN).add ((hm 1 j).comp hN))).aemeasurable)]
  apply tsum_congr
  intro j
  have hme (i : ℤ) : Measurable (fun ω => lagCount (X ω).occupation i j) := (hm i j).comp hN
  have hadd : Measurable (fun ω => lagCount (X ω).occupation 0 j + lagCount (X ω).occupation 1 j) := (hme 0).add (hme 1)
  rw [lintegral_const_mul (gapIndicator s j) hadd,
     lintegral_add_left (hme 0) _, eq, two_mul]

/-- Evaluation of the predicted Dirac comb, including its whole diagonal. -/
theorem pairMeasure_apply_sum {s : Set ℝ} (hs : MeasurableSet s) :
    pairMeasure s = ∑' j : ℤ, gapIndicator s j *
      ((if j = 0 then 1 else 0) + ENNReal.ofReal ((1 - Work2.halfSine j ^ 2)/2)) := by
  classical
  simp only [mul_add, ENNReal.tsum_add, pairMeasure, Measure.add_apply, Measure.sum_apply _ hs]
  congr 1
  · have he : (∑' j : ℤ, gapIndicator s j * (if j = 0 then 1 else 0)) = gapIndicator s 0 := by
      rw [tsum_eq_single 0]
      · simp
      · intro j hj
        simp [hj]
    rw [he, Measure.dirac_apply]
    by_cases hz : (0:ℝ) ∈ s <;> simp [gapIndicator, hz]
  · apply tsum_congr
    intro j
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases hj : (j:ℝ)/2 ∈ s <;> simp [gapIndicator, hj]

/-- Final measure-level implication once the reference covariance and simplicity
have been proved; this lemma does not itself establish those inputs. -/
theorem pairConclusion_of_reference [IsProbabilityMeasure P] (hX : Measurable X)
    (hstat : Stationary P X) (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported)
    (hsi : ∀ᵐ ω ∂P, (X ω).Simple)
    (hc : ∀ j : ℤ, (∫ ω, ((X ω).occupation 0 : ℝ) * (X ω).occupation j ∂P) -
      1/4 = Work2.referenceCov j) : PairConclusion P X := by
  intro s hs
  rw [mean_rawPairs hX hstat hl s, pairMeasure_apply_sum hs]
  apply tsum_congr
  intro j
  congr 1
  let m (ω : Ω) := ((X ω).occupation 0 : ℝ) * (X ω).occupation j
  have hmN (k : ℤ) : Measurable (fun ω => ((X ω).occupation k : ℝ)) :=
    (measurable_of_countable (fun x : ℕ => (x : ℝ))).comp
      ((measurable_pi_apply k).comp (measurable_occupation.comp hX))
  have hm : Measurable m := (hmN 0).mul (hmN j)
  have hnn : ∀ ω, 0 ≤ m ω := by intro ω; dsimp [m]; positivity
  have hi : Integrable m P := (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (by
    filter_upwards [hl, hsi] with ω h₁ h₂
    have hb := (simple_iff_occupation _ h₁).mp h₂
    have b0 : ((X ω).occupation 0 : ℝ) ≤ 1 := by exact_mod_cast hb 0
    have bj : ((X ω).occupation j : ℝ) ≤ 1 := by exact_mod_cast hb j
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn ω)]
    change ((X ω).occupation 0 : ℝ) * (X ω).occupation j ≤ 1
    calc _ ≤ 1 * 1 := mul_le_mul b0 bj (by positivity) (by norm_num)
         _ = 1 := one_mul _)
  have he : (∫⁻ ω, lagCount (X ω).occupation 0 j ∂P) = ENNReal.ofReal (∫ ω, m ω ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hnn)]
    apply lintegral_congr
    intro ω
    simp [m, lagCount, ENNReal.ofReal_mul (by positivity : 0 ≤ ((X ω).occupation 0 : ℝ))]
  rw [he]
  have hv : 2 * (∫ ω, m ω ∂P) = (if j = 0 then 1 else 0) + (1-Work2.halfSine j^2)/2 := by
    have e := hc j
    change (∫ ω, m ω ∂P) - 1/4 = _ at e
    unfold Work2.referenceCov at e
    split_ifs at e ⊢ <;> linarith
  have hw : 0 ≤ (1-Work2.halfSine j^2)/2 := div_nonneg (sub_nonneg.mpr (halfSine_sq_le_one j)) (by norm_num)
  have hw0 : (0:ℝ) ≤ (if j=0 then 1 else 0) := by split_ifs <;> norm_num
  have e := congrArg ENNReal.ofReal hv
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_add hw0 hw] at e
  split_ifs at e ⊢ <;> simpa using e

end Work2.Model

#print axioms Work2.Model.Config.lintegral_lattice
#print axioms Work2.Model.Config.site_mem_anchor
#print axioms Work2.Model.Config.rawPairs_lattice
#print axioms Work2.Model.mean_rawPairs
#print axioms Work2.Model.pairMeasure_apply_sum
#print axioms Work2.Model.pairConclusion_of_reference
