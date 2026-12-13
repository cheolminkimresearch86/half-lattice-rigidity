module

public import Work2.W8CellTensor
public import Work2.W8CellMajorant
public import Work2.W8CellBounds
public import Work2.W8AnchorIntensity
public import Work2.W8RobustDensity
public import Work2.Averages

@[expose] public section

/-! A centered cell can be controlled by separate falling factorials of its
actual count. This avoids identifying labels already constrained to be distinct. -/
noncomputable section
open MeasureTheory Set Classical
open scoped ENNReal
namespace Work2.W8
open Model

def centeredCell : Set ℝ := Ico (-(1/2:ℝ)) (1/2)

def centeredLabels (C : Config) : Finset C.Label :=
  ((C.locallyFinite (-(1/2)) (1/2)).toFinset.sigma (fun _ => Finset.univ)).filter (fun l => l.1 ∈ centeredCell)

theorem centeredLabels_mem (C : Config) (l : C.Label) :
    l ∈ centeredLabels C ↔ l.1 ∈ centeredCell := by
  simp only [centeredLabels,Finset.mem_filter,Finset.mem_sigma,Finset.mem_univ,true_and,and_true,
    Finite.mem_toFinset,mem_setOf_eq]
  refine ⟨fun h => h.2, fun h => ⟨⟨Ico_subset_Icc_self h,Nat.ne_zero_of_lt l.2.isLt⟩,h⟩⟩

theorem realCount_centered (C : Config) : C.realCount centeredCell = (centeredLabels C).card := by
  have h : C.count centeredCell = ((centeredLabels C).card : ℝ≥0∞) := by
    rw [C.count_eq_labelSum,tsum_eq_sum (s := centeredLabels C)]
    · simpa only [Finset.sum_const, nsmul_eq_mul,mul_one] using
        (Finset.sum_congr rfl (fun l hl => Set.indicator_of_mem ((centeredLabels_mem C l).mp hl) (fun _ => (1:ℝ≥0∞))))
    · intro l hl
      rw [Set.indicator_of_notMem ((centeredLabels_mem C l).not.mp hl)]
  simp [Config.realCount,h]

def tensorValue (n : ℕ) (C : Config) := (C.factorialSum (cellTensor cellMajorant n)).re

theorem tensorValue_eq (n : ℕ) (C : Config) :
    tensorValue n C = ∑' l : Fin (n+1) ↪ C.Label, ∏ i, cellWeight (l i).1 := by
  unfold tensorValue Config.factorialSum
  simp_rw [cellTensor_apply,cellMajorant_apply,← Complex.ofReal_prod,← Complex.ofReal_tsum,Complex.ofReal_re]

theorem factorialCount_le_tensorValue (C : Config) (n : ℕ)
    (hs : Summable (fun l : Fin (n+1) ↪ C.Label => cellTensor cellMajorant n (fun i => (l i).1))) :
    ((centeredLabels C).card.descFactorial (n+1) : ℝ) ≤ tensorValue n C := by
  let L := ↥(centeredLabels C)
  let e (l : Fin (n+1) ↪ L) : Fin (n+1) ↪ C.Label := l.trans (Function.Embedding.subtype _)
  have he : Function.Injective e := by
    intro a b he
    apply Function.Embedding.ext
    intro i
    apply Subtype.ext
    exact DFunLike.congr_fun he i
  have hk (l : Fin (n+1) ↪ L) : 1 ≤ ∏ i, cellWeight (e l i).1 := by
    calc
      1 = ∏ _ : Fin (n+1), (1:ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (by intros; norm_num) (fun i _ => ?_)
    have h := (centeredLabels_mem C _).mp (l i).2
    exact cellWeight_lower (abs_le.mpr ⟨h.1,h.2.le⟩)
  have ha : Summable (fun l : Fin (n+1) ↪ C.Label => ∏ i, cellWeight (l i).1) := by
    apply Complex.summable_ofReal.mp
    simpa only [cellTensor_apply,cellMajorant_apply,Complex.ofReal_prod] using! hs
  have hb := Summable.tsum_le_tsum_of_inj (f := fun _ : Fin (n+1) ↪ L => (1:ℝ))
      (g := fun l : Fin (n+1) ↪ C.Label => ∏ i, cellWeight (l i).1) e he
      (fun l _ => Finset.prod_nonneg fun i _ => cellWeight_nonneg _) hk (hasSum_fintype _).summable ha
  rw [tensorValue_eq]
  simpa [tsum_fintype,L,Fintype.card_embedding_eq] using! hb

theorem count_four_decomposition (N : ℕ) :
    (N:ℝ)^4 = (N.descFactorial 4 : ℝ) + 6*(N.descFactorial 3 : ℝ) +
      7*(N.descFactorial 2 : ℝ) + N := by
  rcases N with _|N <;> first | norm_num [Nat.descFactorial] | skip
  rcases N with _|N <;> first | norm_num [Nat.descFactorial] | skip
  rcases N with _|N <;> first | norm_num [Nat.descFactorial] | skip
  rcases N with _|N <;> simp [Nat.descFactorial] <;> ring

theorem tensorReference_upper (n : ℕ) :
    (∫ x : Coordinates (n+1), cellTensor cellMajorant n x * (sineDensity x : ℂ)).re ≤ (16/5:ℝ)^(n+1) := by
  let F := cellTensor cellMajorant n
  have hm : Measurable (@sineDensity (n+1)) := sineGram_det_measurable (fun i => measurable_pi_apply i)
  have H (x : Coordinates (n+1)) : ‖F x * (sineDensity x : ℂ)‖ ≤ ‖F x‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_sineDensity_le_one x)
  have hi : Integrable (fun x => F x * (sineDensity x : ℂ)) :=
    F.integrable.norm.mono' (F.continuous.measurable.mul (Complex.measurable_ofReal.comp hm)).aestronglyMeasurable (ae_of_all _ H)
  have hb := (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans (integral_mono hi.norm F.integrable.norm H))
  change _ ≤ _ at hb
  have hw (x : Coordinates (n+1)) : ‖F x‖ = ∏ i, cellWeight (x i) := by
    simp only [F,cellTensor_apply,norm_prod,cellMajorant_apply,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (cellWeight_nonneg _)]
  simp_rw [hw] at hb
  rw [integral_fintype_prod_volume_eq_prod (ι := Fin (n+1)) (E := fun _ => ℝ) (fun _ x => cellWeight x)] at hb
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hb
  exact hb.trans (pow_le_pow_left₀ (integral_nonneg cellWeight_nonneg) cellWeight_integral_le _)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Config}

theorem integrable_tensorValue (hX : Measurable X) (hst : Stationary P X) (n : ℕ)
    (hm : LocalMoment P X (n+1)) : Integrable (fun ω => tensorValue n (X ω)) P :=
  (integrable_factorial_of_stationary hX hst (Nat.zero_lt_succ _) hm _).re

theorem tensorValue_upper_of_matches (hX : Measurable X) (hst : Stationary P X) {n : ℕ} (hn : n+1≤4)
    (hm : LocalMoment P X (n+1)) (hc : Matches P X (n+1)) :
    (∫ ω, tensorValue n (X ω) ∂P) ≤ (16/5:ℝ)^(n+1) := by
  have ht : StrictTest (cellTensor cellMajorant n) := strict_cellTensor _ cellMajorant_band n (by
    have hh : (n+1 : ℝ) ≤ 4 := by exact_mod_cast hn
    push_cast; linarith)
  have hh := congrArg Complex.re (hc _ ht)
  have hi := integrable_factorial_of_stationary hX hst (Nat.zero_lt_succ n) hm (cellTensor cellMajorant n)
  have he : (∫ ω, tensorValue n (X ω) ∂P) = (∫ ω, (X ω).factorialSum (cellTensor cellMajorant n) ∂P).re :=
    integral_re hi
  exact (he.trans hh).le.trans (tensorReference_upper n)

#print axioms factorialCount_le_tensorValue
#print axioms tensorValue_upper_of_matches
end Work2.W8
