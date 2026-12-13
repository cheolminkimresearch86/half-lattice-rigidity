module

public import Work2.PeriodicMoments
public import Work2.W8AnchorRaw

@[expose] public section

/-! Per-period sharp factorial gap counts. No continuity of the gap test and no
simplicity of the input family are required. -/
noncomputable section
open Set MeasureTheory Classical
open scoped ENNReal
namespace Work2.Periodization
open Model

variable {N : ℕ}
abbrev Partner (i : Fin N) := {p : Fin N × ℤ // p ≠ (i,0)}
abbrev PairCode (N : ℕ) := Σ i : Fin N, ℤ × Partner i

private def atPair (c : PairCode N) : Fin 2 ↪ (Fin N × ℤ) where
  toFun := ![(c.1,c.2.1), (c.2.2.val.1,c.2.2.val.2+c.2.1)]
  inj' := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all
    all_goals
      exfalso
      apply c.2.2.property
      apply Prod.ext
      · first | exact he.1.symm | exact he.1
      · exact he.2

private def pairEquiv (N : ℕ) : PairCode N ≃ (Fin 2 ↪ (Fin N × ℤ)) where
  toFun := atPair
  invFun := fun p => ⟨(p 0).1,(p 0).2,⟨((p 1).1,(p 1).2-(p 0).2),by
    intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp at h1 h2
    have he : p 1 = p 0 := Prod.ext h1 (by omega)
    exact (by decide : (1:Fin 2) ≠ 0) (p.injective he)⟩⟩
  left_inv := by
    rintro ⟨i,k,⟨⟨j,m⟩,hm⟩⟩
    refine Sigma.ext ?_ ?_
    · rfl
    apply heq_of_eq
    refine Prod.ext ?_ ?_
    · rfl
    apply Subtype.ext
    exact Prod.ext rfl (add_sub_cancel_right m k)
  right_inv := by
    intro p
    apply Function.Embedding.ext
    intro i
    fin_cases i <;> simp [atPair]

def baseGap (V : ℝ) (y : Fin N → ℝ) (i : Fin N) (p : Partner i) :=
  y p.val.1 - y i + (p.val.2:ℝ)*V

def baseGapMass (V : ℝ) (y : Fin N → ℝ) (s : Set ℝ) : ℝ≥0∞ :=
  ∑' (i : Fin N) (p : Partner i), s.indicator (fun _ => 1) (baseGap V y i p)

theorem unique_anchor (V : ℝ) (hV : 0 < V) (y : Fin N → ℝ) (z : ℝ) (i : Fin N) :
    ∃! k : ℤ, pos V y z (i,k) ∈ Ioc 0 V := by
  have h := existsUnique_add_zsmul_mem_Ioc hV (V*z+y i) 0
  simp only [zero_add,zsmul_eq_mul] at h
  convert h using 3 with k
  unfold pos
  ring_nf

private theorem samplePeriod (V : ℝ) (hV : 0 < V) (y : Fin N → ℝ) (z : ℝ) (s : Set ℝ)
    (hs : MeasurableSet s) :
    (config V hV y z).sampleAnchor 1 false
      (Ioc 0 V ×ˢ ((fun v : Coordinates 1 => v 0) ⁻¹' s)) = baseGapMass V y s := by
  let A := Ioc 0 V ×ˢ ((fun v : Coordinates 1 => v 0) ⁻¹' s)
  have hA : MeasurableSet A := measurableSet_Ioc.prod ((measurable_pi_apply 0) hs)
  rw [Config.sampleAnchor_apply _ _ _ hA]
  simp only [Bool.false_eq_true, ↓reduceIte]
  let e := (pairEquiv N).trans ((Equiv.refl (Fin 2)).embeddingCongr
    (Config.occurrenceEquiv _ (locallyFinite V hV y z)))
  change (∑' l : Fin 2 ↪ (Config.ofLabels (pos V y z) (locallyFinite V hV y z)).Label, A.indicator 1 (anchorChart (n:=1) (fun i => (l i).1))) = _
  rw [← e.tsum_eq, ENNReal.tsum_sigma']
  unfold baseGapMass
  apply tsum_congr
  intro i
  rw [ENNReal.tsum_prod']
  obtain ⟨k0,hk0,hu⟩ := unique_anchor V hV y z i
  let g (k : ℤ) (p : Partner i) := if pos V y z (i,k) ∈ Ioc 0 V then
    s.indicator (fun _ => (1:ℝ≥0∞)) (baseGap V y i p) else 0
  have he (k : ℤ) (p : Partner i) :
      A.indicator (1 : (ℝ × Coordinates 1) → ℝ≥0∞)
        (anchorChart (fun j => ((e ⟨i,k,p⟩) j).1)) = g k p := by
    have hn : pos V y z (p.val.1,p.val.2+k) - pos V y z (i,k) = baseGap V y i p := by
      unfold pos baseGap; push_cast; ring
    have e0 : ((e ⟨i,k,p⟩) 0).1 = pos V y z (i,k) := rfl
    have e1 : ((e ⟨i,k,p⟩) 1).1 = pos V y z (p.val.1,p.val.2+k) := rfl
    have hh : anchorChart (n:=1) (fun j => ((e ⟨i,k,p⟩) j).1) ∈ A ↔
        pos V y z (i,k) ∈ Ioc 0 V ∧ baseGap V y i p ∈ s := by
      change ((((e ⟨i,k,p⟩) 0).1 ∈ Ioc 0 V ∧ ((e ⟨i,k,p⟩) 1).1 - ((e ⟨i,k,p⟩) 0).1 ∈ s) ↔ _)
      rw [e0,e1,hn]
    by_cases ha : pos V y z (i,k) ∈ Ioc 0 V
    · by_cases hb : baseGap V y i p ∈ s
      · rw [Set.indicator_of_mem (hh.mpr ⟨ha,hb⟩)]
        simp only [g,if_pos ha, Set.indicator_of_mem hb,Pi.one_apply]
      · rw [Set.indicator_of_notMem (fun q => hb (hh.mp q).2)]
        simp only [g,if_pos ha, Set.indicator_of_notMem hb]
    · rw [Set.indicator_of_notMem (fun q => ha (hh.mp q).1)]
      simp only [g,if_neg ha]
  change (∑' (k : ℤ) (p : Partner i), A.indicator 1 (anchorChart (fun j => ((e ⟨i,k,p⟩) j).1))) = _
  simp_rw [he]
  rw [tsum_eq_single k0]
  · simp only [g,if_pos hk0]
  · intro k hk
    have ha : pos V y z (i,k) ∉ Ioc 0 V := fun hh => hk (hu k hh)
    simp only [g,if_neg ha,tsum_zero]

theorem reduced_period (V : ℝ) (hV : 0 < V) (y : Fin N → ℝ) (s : Set ℝ)
    (hs : MeasurableSet s) :
    ENNReal.ofReal V * factorialPairReduced Suspension.phaseLaw (config V hV y) s =
      baseGapMass V y s := by
  have hm := measurable_config V hV y
  let B := (fun v : Coordinates 1 => v 0) ⁻¹' s
  have hb : MeasurableSet B := (measurable_pi_apply 0) hs
  have hprod := factorialAnchorLaw_eq_prod hm (stationary V hV y) 1 (local_moments V hV y 2)
  have he := congrArg (fun μ : Measure (ℝ × Coordinates 1) => μ (Ioc 0 V ×ˢ B)) hprod
  letI := tupleAnchorLaw_finiteOnCompacts hm 1 false (local_moments V hV y 2)
  letI : IsFiniteMeasureOnCompacts (factorialReduced Suspension.phaseLaw (config V hV y) 1) :=
    finiteOnCompacts_unitSlice (tupleAnchorLaw Suspension.phaseLaw (config V hV y) 1 false)
  rw [Measure.prod_prod, Real.volume_Ioc, sub_zero] at he
  rw [factorialPairReduced,Measure.map_apply (measurable_pi_apply 0) hs]
  rw [← he, tupleAnchorLaw_apply hm 1 false (measurableSet_Ioc.prod hb)]
  simp only [B,samplePeriod V hV y _ s hs,lintegral_const,measure_univ,mul_one]

/-- Artificial wrapped partners of a gap of size at most M occupy opposite endpoint strips. -/
theorem wrap_localization {a b M V : ℝ} (ha : a ∈ Ioc 0 V) (hb : b ∈ Ioc 0 V)
    (hM : 0 ≤ M) (hV : 2*M < V) {k : ℤ} (hk : k ≠ 0) (hgap : |b-a+(k:ℝ)*V| ≤ M) :
    (k = 1 ∧ V-M ≤ a ∧ b ≤ M) ∨ (k = -1 ∧ a ≤ M ∧ V-M ≤ b) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hgap
  have hv : 0 < V := by linarith
  have h1 : -(1:ℤ) ≤ k := by
    by_contra! hh
    have h2 : (k:ℝ) ≤ -2 := by exact_mod_cast (show k ≤ -2 by omega)
    nlinarith [mul_le_mul_of_nonneg_right h2 hv.le, ha.1,hb.2]
  have h2 : k ≤ 1 := by
    by_contra! hh
    have h3 : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    nlinarith [mul_le_mul_of_nonneg_right h3 hv.le, ha.2,hb.1]
  have he : k=1 ∨ k= -1 := by omega
  rcases he with h|h <;> subst k <;> norm_num at hl hu
  · exact Or.inl ⟨rfl, by linarith [hb.1], by linarith [ha.2]⟩
  · exact Or.inr ⟨rfl, by linarith [hb.2], by linarith [ha.1]⟩

end Work2.Periodization
