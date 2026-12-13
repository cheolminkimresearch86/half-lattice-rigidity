module
public import Work2.W13PhysicalDensity
public import Work2.W8RobustDensity
public import Work2.Averages
public import Work2.ArithmeticObligations
@[expose] public section
noncomputable section
open Set Finset MeasureTheory Filter
open scoped Topology
namespace Work2.Arithmetic
open Model
variable {n : ℕ}

theorem sine_test_integrable (F : SchwartzMap (Coordinates n) ℂ) :
    Integrable (fun x => F x * (sineDensity x : ℂ)) := by
  have hm : Measurable (@sineDensity n) := sineGram_det_measurable (fun i => measurable_pi_apply i)
  apply F.integrable.norm.mono' (F.continuous.measurable.mul
    (Complex.measurable_ofReal.comp hm)).aestronglyMeasurable
  filter_upwards with x
  change ‖F x * (sineDensity x : ℂ)‖ ≤ ‖F x‖
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) (W8.abs_sineDensity_le_one x)

def sineFunctional (n : ℕ) : SchwartzMap (Coordinates n) ℂ →ₗ[ℂ] ℂ where
  toFun := sineTest
  map_add' F G := by
    unfold sineTest
    rw [←integral_add (sine_test_integrable F) (sine_test_integrable G)]
    simp only [SchwartzMap.add_apply,add_mul]
  map_smul' c F := by
    change (∫ x, (c*F x)*(sineDensity x:ℂ))=c*∫ x,F x*(sineDensity x:ℂ)
    simp only [mul_assoc,integral_const_mul]

def physicalFunctional (n : ℕ) (h : normalizedCounting) (T : ℝ) (ht : 1<T) :
    SchwartzMap (Coordinates n) ℂ →ₗ[ℂ] ℂ where
  toFun F := physicalTest h F T
  map_add' F G := by
    unfold physicalTest
    rw [←add_div,←integral_add (physical_integrable h F ht).1 (physical_integrable h G ht).1]
    congr 1
    apply integral_congr_ae
    filter_upwards with s
    obtain ⟨C,hC,hF⟩ := schwartz_product_decay F 4
    obtain ⟨D,hD,hG⟩ := schwartz_product_decay G 4
    have hs := physical_weight_summable h (Real.log_pos ht) s
    exact (all_tuple_bound _ F hC hF hs).1.tsum_add (all_tuple_bound _ G hD hG hs).1
  map_smul' c F := by
    change (∫ s in Ioc T (2*T), physicalTuple h (c • F) T s)/(T:ℂ) =
      c*((∫ s in Ioc T (2*T),physicalTuple h F T s)/(T:ℂ))
    rw [←mul_div_assoc,←integral_const_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards with s
    unfold physicalTuple tupleSum
    rw [←tsum_mul_left]
    rfl

def referenceWeight (n : ℕ) := ∫ x : Coordinates n, ∏ i,(1+‖x i‖)^(-(4:ℝ))

theorem referenceWeight_nonneg (n : ℕ) : 0 ≤ referenceWeight n :=
  integral_nonneg (fun _ => prod_nonneg (fun _ _ => by positivity))

theorem sine_functional_decay (F : SchwartzMap (Coordinates n) ℂ)
    {ε : ℝ} (hF : ∀ x, ‖F x‖ ≤ ε * ∏ i,(1+‖x i‖)^(-(4:ℝ))) :
    ‖sineFunctional n F‖ ≤ ε * referenceWeight n := by
  have hi : Integrable (fun x : Coordinates n => ∏ i,(1+‖x i‖)^(-(4:ℝ))) :=
    Integrable.fintype_prod (fun _ : Fin n => integrable_one_add_norm (E:=ℝ) (μ:=volume) (r:=4) (by norm_num))
  unfold referenceWeight
  rw [←integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (sine_test_integrable F).norm (hi.const_mul ε) ?_)
  intro x
  dsimp
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (norm_nonneg _) (W8.abs_sineDensity_le_one x)).trans (hF x)

theorem physical_functional_decay (h : normalizedCounting) (F : SchwartzMap (Coordinates n) ℂ)
    {ε T : ℝ} (ht : 1<T) (he : 0≤ε) (hF : ∀ x, ‖F x‖ ≤ ε * ∏ i,(1+‖x i‖)^(-(4:ℝ))) :
    ‖physicalFunctional n h T ht F‖ ≤ ε * physicalMeanWeight h n T := by
  have hp : 0<T := by linarith
  change ‖physicalTest h F T‖ ≤ _
  rw [physicalTest,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,physicalMeanWeight,
    ←mul_div_assoc,←integral_const_mul]
  refine div_le_div_of_nonneg_right ((norm_integral_le_integral_norm _).trans
    (integral_mono (physical_integrable h F ht).1.norm
      ((physical_integrable h F ht).2.const_mul ε) ?_)) hp.le
  intro s
  exact (all_tuple_bound _ F he hF (physical_weight_summable h (Real.log_pos ht) s)).2

theorem physical_tensor_extension (h : normalizedCounting) (hm : UniformPhysicalMoment h n)
    (hT : ∀ G : SchwartzMap (Coordinates n) ℂ, TensorProbe G →
      Tendsto (physicalTest h G) atTop (𝓝 (sineTest G)))
    (F : SchwartzMap (Coordinates n) ℂ) (hf : StrictTest F) :
    Tendsto (physicalTest h F) atTop (𝓝 (sineTest F)) := by
  obtain ⟨B,hB,hb⟩ := hm
  let R := sineFunctional n
  let S (T : ℝ) := if hT : 1<T then physicalFunctional n h T hT else 0
  have eq (T : ℝ) (ht : 1<T) (G : SchwartzMap (Coordinates n) ℂ) : S T G = physicalTest h G T := by
    dsimp [S];rw [dif_pos ht]; rfl
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hr := referenceWeight_nonneg n
  let δ := ε/(2*(B+referenceWeight n+1))
  have hd : 0<δ := by unfold δ;positivity
  obtain ⟨K,hK,G,c,hG,hclose⟩ := physical_tensor_dense F hf hd
  let Q := ∑ j, c j • G j
  have hlim : Tendsto (fun T => S T Q) atTop (𝓝 (R Q)) := by
    dsimp only [Q];simp only [map_sum,map_smul,smul_eq_mul]
    apply tendsto_finsetSum
    intro j _
    apply tendsto_const_nhds.mul
    refine (hT (G j) (hG j)).congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht using (eq T ht _).symm
  filter_upwards [hb,eventually_gt_atTop (1:ℝ), Metric.tendsto_nhds.mp hlim (ε/2) (by positivity)]
    with T ht ht' hh
  rw [dist_eq_norm] at hh ⊢
  have HP : ‖S T (F-Q)‖ ≤ δ*B := by
    dsimp [S]
    rw [dif_pos ht']
    exact (physical_functional_decay h _ ht' hd.le hclose).trans (mul_le_mul_of_nonneg_left ht hd.le)
  have HR : ‖R (F-Q)‖ ≤ δ*referenceWeight n := sine_functional_decay _ hclose
  rw [map_sub] at HP HR
  rw [←eq T ht' F]
  change ‖S T F - R F‖ < _
  have hd' : δ*(2*(B+referenceWeight n+1))=ε := div_mul_cancel₀ _ (by positivity)
  calc
    _ = ‖(S T F-S T Q)+(S T Q-R Q)+(-(R F-R Q))‖ := by congr 1;abel
    _ ≤ ‖S T F-S T Q+(S T Q-R Q)‖ + ‖-(R F-R Q)‖ := norm_add_le _ _
    _ ≤ (‖S T F-S T Q‖ + ‖S T Q-R Q‖)+‖R F-R Q‖ := by rw [norm_neg];gcongr;exact norm_add_le _ _
    _ < _ := by linarith only [HP,HR,hh,hd',hd]

theorem signed_of_physical_tensors (h : normalizedCounting) (hg : (ordinates h).SignedCellGrowth)
    (hm : ∀ n, 2 ≤ n → UniformPhysicalMoment h n)
    (hT : ∀ {k : ℕ}, 2≤k → ∀ G : SchwartzMap (Coordinates k) ℂ, TensorProbe G →
      Tendsto (physicalTest h G) atTop (𝓝 (sineTest G))) : SignedAllOrders h := by
  intro k hk F hf
  exact signed_limit_of_physical h hg F (hm k hk) (physical_tensor_extension h (hm k hk) (hT hk) F hf)

#print axioms physical_functional_decay
#print axioms sine_functional_decay
#print axioms signed_of_physical_tensors
end Work2.Arithmetic
