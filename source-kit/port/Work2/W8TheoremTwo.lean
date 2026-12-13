module

public import Work2.W8RobustSevenUpper
public import Work2.W8CellL4
public import Work2.W8CentralCertificate
public import Work2.W8TripleCriterion
public import Work2.W8LinearCertificate
public import Work2.W8DensityCertificate
public import Work2.W8VarianceCertificate

@[expose] public section

/-! The original quantitative theorem and the separate robustness statement of
Appendix A. The latter allows an intensity error and uses seven inequalities
on the actual stationary process. -/
noncomputable section
open MeasureTheory Set
namespace Work2.W8
open Model Quantitative

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → Config}

/-- Unit-cell fourth moments imply finite local fourth moments, including
counts of closed intervals with atoms at the endpoints. -/
theorem localMoment_of_unitCellL4 (hX : Measurable X) (h : UnitCellL4 P X) :
    LocalMoment P X 4 := by
  have hi (a : ℝ) (N : ℕ) :
      MemLp (fun ω => (X ω).realCount (Ico a (a+N))) 4 P := by
    induction N with
    | zero => simpa [Config.realCount,Config.count] using! (MemLp.zero (μ:=P) (ε:=ℝ) (p:=4))
    | succ N ih =>
      let g := fun ω => (X ω).realCount (Ico (a+N) (a+N+1))
      have hg : MemLp g 4 P := (h (a+N)).trans_lt (by norm_num)
      convert! ih.add hg using 1
      funext ω
      simp only [Pi.add_apply,g,Config.realCount,Nat.cast_succ]
      simp_rw [← Config.countingMeasure_apply _ measurableSet_Ico]
      rw [← ENNReal.toReal_add measure_Ico_lt_top.ne measure_Ico_lt_top.ne,
        ← measure_union (Set.disjoint_left.mpr (by rintro x ⟨_,h₁⟩ ⟨h₂,_⟩;linarith)) measurableSet_Ico,
        Ico_union_Ico_eq_Ico (by simp) (by linarith),add_assoc]
  intro a b
  obtain ⟨N,hN⟩ := exists_nat_gt (b-a)
  have hm : MemLp (fun ω => (X ω).realCount (Icc a b)) 4 P := by
    apply (hi a N).mono' ((Config.measurable_realCount measurableSet_Icc).comp hX).aestronglyMeasurable
    filter_upwards with ω
    simp only [Function.comp_apply,Config.realCount,Real.norm_of_nonneg ENNReal.toReal_nonneg]
    rw [← Config.countingMeasure_apply _ measurableSet_Icc,← Config.countingMeasure_apply _ measurableSet_Ico]
    apply ENNReal.toReal_mono measure_Ico_lt_top.ne
    exact measure_mono (fun x hx => ⟨hx.1,by linarith [hx.2]⟩)
  simpa only [Real.norm_of_nonneg ENNReal.toReal_nonneg,Config.realCount] using
    (show MemLp (fun ω => (X ω).realCount (Icc a b)) (4:ℕ) P from hm).integrable_norm_pow (by decide)

/-- The manuscript's robust formulation at M = 10^24 t^(-4). -/
theorem robust_short_mass (hX : Measurable X) (hs : Stationary P X)
    {d M t : ℝ} (hd : 0<d) (hd' : d<1/2) (ht : 0<t) (ht' : t≤1/16)
    (hsz : t^4*M=10^24) (hD : defectMass P X M (radius M d)≤2*M⁻¹^2)
    (hseven : SevenBounds P X t ht) : shortMass P X d ≤ 200*t := by
  have htp : 0<t^4 := by positivity
  have hMp : 0<M := pos_of_mul_pos_right (by linarith only [hsz] : 0<t^4*M) htp.le
  have hM : 1≤M := by
    have h4 := pow_le_one₀ ht.le (by linarith : t≤1) (n:=4)
    linarith [mul_le_mul_of_nonneg_right h4 hMp.le]
  have htM : scale M = t := (pow_left_inj₀ (scale_pos hMp).le ht.le (by decide : 4≠0)).mp
    (mul_right_cancel₀ hMp.ne' ((scale_fourth hMp).trans hsz.symm))
  subst t
  exact shortMass_of_seven hX hs ((localMoment_of_unitCellL4 hX hseven.2.1).lower hX (by decide))
    hd hd' hM ht' hD hseven

#print axioms localMoment_of_unitCellL4
#print axioms robust_short_mass
/-- The original unrestricted correlation identities imply each of the seven
quantitative bounds. All tests and variance estimates here are proved in the
project. -/
theorem seven_of_matches (hX : Measurable X) (hs : Stationary P X) (hu : UnitIntensity P X)
    (h₄ : LocalMoment P X 4) (hc₂ : Matches P X 2) (hc₃ : Matches P X 3)
    (hc₄ : Matches P X 4) {t : ℝ} (ht : 0<t) (htu : t≤1/16) : SevenBounds P X t ht := by
  have hm₁ := h₄.lower hX (by decide : 1≤4)
  have hm₂ := h₄.lower hX (by decide : 2≤4)
  have hm₃ := h₄.lower hX (by decide : 3≤4)
  have hcell := unitCellL4_of_matches hX hs hu h₄ hc₂ hc₃ hc₄
  refine ⟨?_,hcell,?_,?_,?_,?_,?_⟩
  · rw [processIntensity_eq_one hX hu];simp;positivity
  · rw [triple_signed_exact hX hs hm₃ hcell hc₃, abs_zero]
    positivity
  · rw [central_match_exact hX hs hu hm₂ hc₂ ht, sub_self, abs_zero]
    positivity
  · exact density_variance_of_matches hX hs hm₂ hcell hu hc₂ ht htu
  · exact weighted_variance_of_matches ht htu hX hcell hc₂ hc₃ hc₄
  · exact difference_mean_of_matches hX hs hm₁ hcell hu hc₂ ht htu

/-- Theorem 2, including all real M ≥ 1, for the original point-process
hypotheses. Lattice support is not assumed. -/
theorem close_theorem_two {d M : ℝ} (hX : Measurable X) (hs : Stationary P X)
    (hm : LocalMoment P X 4) (h₂ : Matches P X 2) (hd : 0<d) (hd' : d<1/2) (hM : 1≤M)
    (hD : defectMass P X M (radius M d)≤M⁻¹^2)
    (hAll : ∀ ht : 0<scale M, scale M≤1/16 → SevenBounds P X (scale M) ht) :
    shortMass P X d≤2*10^8*M^(-(1/4:ℝ)) := by
  have hMp : 0<M := by linarith
  have ht := scale_pos hMp
  by_cases hsize : scale M≤1/16
  · have htwoD : defectMass P X M (radius M d)≤2*M⁻¹^2 := by linarith [sq_nonneg M⁻¹]
    have hseven := hAll ht hsize
    have h := robust_short_mass hX hs hd hd' ht hsize (scale_fourth hMp) htwoD hseven
    convert! h using 1
    unfold scale
    ring
  · exact theorem_two_small hX hs (hm.lower hX (by decide)) h₂ hd'.le hM
      (lt_of_not_ge (fun H => hsize ((scale_le_threshold hMp).mpr H)))

theorem theorem_two (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Config) :
    TheoremTwoTarget P X := by
  intro hX hs hu hm h₂ h₃ h₄ d M hd hd' hM hD
  exact close_theorem_two hX hs hm h₂ hd hd' hM hD
    (fun ht hsize => seven_of_matches hX hs hu hm h₂ h₃ h₄ ht hsize)

#print axioms seven_of_matches
#print axioms theorem_two
end Work2.W8
