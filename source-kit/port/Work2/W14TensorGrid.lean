module
public import Work2.W14TensorRates
public import Work2.W13PhysicalExtension
@[expose] public section

/-! A finite, rationally enumerable frequency grid. Bounding the sum of the
absolute values of the complex coefficients suffices for error transfer.
Their values are neither computed nor used by the grid algorithm. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Finset
namespace Work2.Arithmetic
open Model

def tensorGridQ (n M S : ℕ) : Finset (Fin n → ℤ) :=
  (gridKeys n M).filter fun j =>
    (∑ i, |centerQ M j i|) ≤ 2-1/(S:ℚ)+n/(2*(M:ℚ))

theorem tensorGridQ_eq (n M S : ℕ) :
    tensorGridQ n M S = retained (n:=n) M (1/(S:ℝ)) := by
  ext j
  simp only [tensorGridQ,retained,mem_filter,bandwidth,center]
  apply and_congr_right
  intro _
  rw [←Rat.cast_le (K:=ℝ)]
  push_cast
  rfl

def tensorPrecision (n : ℕ) (K : ℚ) (C E : ℕ) : ℕ := 1+E*(C+tensorB n K+4^n)

theorem tensorPrecision_pos (n : ℕ) (K : ℚ) (C E : ℕ) : 0<tensorPrecision n K C E := by
  unfold tensorPrecision
  omega

noncomputable section
variable {n : ℕ} {K σ : ℚ}

theorem tensor_coefficient_sum (F : SchwartzMap (Coordinates n) ℂ) (M : ℕ) (s : ℝ) :
    (∑ j : ↥(retained (n:=n) M s), ‖∫ ξ in gridBox M j.val, fourier F ξ‖)
      ≤ ∫ u, ‖fourier F u‖ := by
  let T := ↥(retained (n:=n) M s)
  let U (j : T) := gridBox M j.val
  have hd : Pairwise (Function.onFun Disjoint U) :=
    fun _ _ h => boxes_disjoint M (Subtype.val_injective.ne h)
  have hi := (fourier_integrable F).norm
  have hb := setIntegral_le_integral (s:=⋃ j, U j) hi (ae_of_all _ (fun _ => norm_nonneg _))
  have hu : ∀ j : T, MeasurableSet (U j) := fun j => box_measurable M j.val
  rw [integral_iUnion hu hd hi.integrableOn,tsum_fintype] at hb
  exact le_trans (sum_le_sum (fun _ _ => norm_integral_le_integral_norm _)) hb

theorem referenceWeight_bound (n : ℕ) : referenceWeight n ≤ 4^n := by
  have hi : Integrable (fun x : Coordinates n => ∏ i, (1+(x i)^2)⁻¹) :=
    Integrable.fintype_prod (fun _ : Fin n => integrable_inv_one_add_sq)
  refine (integral_mono_of_nonneg (ae_of_all _ (fun _ =>
    prod_nonneg (fun _ _ => by positivity))) hi (ae_of_all _ ?_)).trans ?_
  · intro x
    apply prod_le_prod₀ (fun _ _ => by positivity)
    intro i _
    refine le_trans (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg _))
      (show -(4:ℝ) ≤ -2 by norm_num)) ?_
    rw [Real.rpow_neg (by positivity), show (1+‖x i‖)^(2:ℝ) = (1+‖x i‖)^2 from Real.rpow_natCast _ 2,
      Real.norm_eq_abs]
    exact inv_anti₀ (by positivity) (by nlinarith [sq_abs (x i), abs_nonneg (x i)])
  · rw [integral_fintype_prod_volume_eq_prod (E:=fun _ : Fin n => ℝ) (fun _ x => (1+x^2)⁻¹)]
    simp only [integral_univ_inv_one_add_sq,prod_const,card_univ,Fintype.card_fin]
    exact pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le _

/-- The finite family of tests is specified by integers and rational numbers.
The predicate expresses the remaining error checks at a given height T. -/
def GridAccuracy (h : normalizedCounting) (n : ℕ) (K σ : ℚ) (e : ℕ) (T : ℝ) : Prop :=
  let D := physicalTaper n K σ e
  let M := physicalMesh n K σ e
  ∀ j ∈ tensorGridQ n M (tensorS σ), ∀ G : SchwartzMap (Coordinates n) ℂ,
    StrictTest G → (∀ x, G x=∏ i,modulation (center M j i) (x i)*
      (Cutoffs.chi ((1/(D:ℝ))*x i):ℂ)) →
    ‖physicalTest h G T - sineTest G‖ ≤ 1/(e:ℝ)

theorem tensorGrid_width (n : ℕ) (K : ℚ) (hσ : 0<σ) (e : ℕ) :
    let D := physicalTaper n K σ e
    let M := physicalMesh n K σ e
    ∀ j ∈ tensorGridQ n M (tensorS σ), (∑ i, (|centerQ M j i|+1/(D:ℚ)))<2 := by
  intro D M j hj
  rw [tensorGridQ_eq] at hj
  have hr := (mem_filter.mp hj).2
  have hm := (physical_mesh_sizes n K hσ e).2.2
  rw [←Rat.cast_lt (K:=ℝ)]
  push_cast
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change bandwidth (center M j)+n*(1/(D:ℝ))<2
  change n/(2*(M:ℝ))+n*(1/(D:ℝ)) < 1/(tensorS σ:ℝ) at hm
  linarith

#print axioms tensorGridQ
#print axioms tensorGridQ_eq
#print axioms tensor_coefficient_sum
#print axioms referenceWeight_bound
#print axioms tensorGrid_width
end
end Work2.Arithmetic
