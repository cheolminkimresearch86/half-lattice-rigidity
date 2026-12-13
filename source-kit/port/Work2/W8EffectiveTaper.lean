module

public import Work2.W8WindowCutoffTransfer
public import Work2.W8WindowTails
public import Work2.TensorApproximation

@[expose] public section

/-! An explicit linear modulus for the physical cutoff error in every windowed
statistic, uniform over all laws with the stated factorial unit-cell bound. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Work2.W8
open Model QuantWindows Cutoffs

def taperConstant (n : ℕ) (B C L : ℝ) : ℝ := 8*n*C*B*(7*(max 1 (6*L))^8)^n

private theorem v_weighted {L : ℝ} (hL : 0<L) (x : ℝ) :
    v (x/L)*max 1 |x| ≤ (max 1 (6*L))^8*envelope (1/2) x := by
  let A := max 1 (6*L)
  let R := max 1 |x|
  let U := max 1 (|x|/(6*L))
  let S := max 1 ((1/2)*|x|)
  have a1 : 1≤A := le_max_left _ _
  have r1 : 1≤R := le_max_left _ _
  have u1 : 1≤U := le_max_left _ _
  have s1 : 1≤S := le_max_left _ _
  have sp : 0<S := zero_lt_one.trans_le s1
  have rp : 0<R := zero_lt_one.trans_le r1
  have up : 0<U := zero_lt_one.trans_le u1
  have ap : 0<A := zero_lt_one.trans_le a1
  have sr : S ≤ R := max_le_max le_rfl (by nlinarith [abs_nonneg x])
  have rA : R ≤ A*U := by
    apply max_le ((mul_le_mul a1 u1 zero_le_one ap.le).trans' (by norm_num))
    apply ((div_le_iff₀ (by positivity : 0<6*L)).mp (le_max_right 1 (|x|/(6*L)))).trans
    change U*(6*L) ≤ A*U
    rw [mul_comm U]
    exact mul_le_mul_of_nonneg_right (le_max_right 1 (6*L)) up.le
  have hr : U⁻¹ ≤ A/R := (le_div_iff₀ rp).mpr (by
    rw [←div_eq_inv_mul,div_le_iff₀ up];exact rA)
  have hv := (v_le_majorant (x/L)).trans_eq (majorant_scale hL x)
  change v (x/L) ≤ U⁻¹^8 at hv
  calc
    _ ≤ (A/R)^8*R := mul_le_mul_of_nonneg_right (hv.trans (pow_le_pow_left₀ (by positivity) hr 8)) rp.le
    _ ≤ A^8*(R⁻¹*(S^2)⁻¹) := by
      field_simp
      exact (pow_le_pow_left₀ sp.le sr 2).trans (pow_le_pow_right₀ r1 (by decide : 2 ≤ 6))
    _ = _ := by rw [envelope_max (by norm_num : 0<(1/2:ℝ))]

private theorem radius_prod {n : ℕ} (x : Coordinates n) :
    (∑ i,|x i|) ≤ n*∏ i,max 1 |x i| := by
  calc
    _ ≤ ∑ _i : Fin n, ∏ j,max 1 |x j| := by
      apply Finset.sum_le_sum
      intro i _
      apply (le_max_right 1 _).trans
      calc
        max 1 |x i| = ∏ j : Fin n, (if j=i then max 1 |x j| else 1) := by simp
        _ ≤ _ := by
          apply Finset.prod_le_prod₀
          · intro j _;split <;> positivity
          · intro j _;split <;> simp
    _ = _ := by simp

private theorem tensor_tsum {n : ℕ} {W : ℤ → ℝ} (hW : Summable W) (h₀ : ∀ j,0≤W j) :
    (∑' j : Fin n → ℤ,∏ i,W (j i))=(∑' j,W j)^n := by
  have A := tsum_tensor_weights n (fun _ i => ENNReal.ofReal (W i))
  simp only [←ENNReal.ofReal_prod_of_nonneg (fun i _ => h₀ _),←ENNReal.ofReal_tsum_of_nonneg h₀ hW,
    Finset.prod_const, Finset.card_univ,Fintype.card_fin] at A
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun j => Finset.prod_nonneg (fun i _ => h₀ _)) (product_envelope_summable hW h₀),
    ←ENNReal.ofReal_pow (tsum_nonneg h₀)] at A
  simpa only [ENNReal.toReal_ofReal (tsum_nonneg (fun j => Finset.prod_nonneg (fun i _ => h₀ _))),
    ENNReal.toReal_ofReal (pow_nonneg (tsum_nonneg h₀) n)] using congrArg ENNReal.toReal A

theorem effective_taper_error {n : ℕ} {B C L : ℝ} (hB : 0≤B) (hC : 0≤C) (hL : 0<L)
    (μ : Measure (Coordinates n)) (hμ : ∀ j, μ (unitCube j) ≤ ENNReal.ofReal B)
    (g : Coordinates n → ℝ) (hb : ∀ x, |g x|≤C*∏ i, v (x i/L)) (a : ℝ) :
    |∫ x, g x*(1-coordinateTaper a x) ∂μ| ≤ |a| * taperConstant n B C L := by
  let A := (max 1 (6*L))^8
  let w (j : ℤ) := envelope (1/2) (cellRadius j)
  have hw := envelope_cell_sum (by norm_num : (0:ℝ)<1/2) (by norm_num)
  have h₀ (j) : 0≤w j := envelope_nonneg _ _
  have h7 : (∑' j,w j)≤7 := by
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))
    norm_num at hw
    linarith [hw.2]
  have hs : Summable (fun j : Fin n → ℤ => ∏ i,w (j i)) := product_envelope_summable hw.1 h₀
  let Z := 8*|a| * n*C*A^n
  have hZ : 0≤Z := by dsimp [Z,A];positivity
  let d := fun j : Fin n → ℤ => Z*∏ i,w (j i)
  have hd := hs.mul_left Z
  have h₁ j : 0≤d j := mul_nonneg hZ (Finset.prod_nonneg (fun i _ => h₀ _))
  have hcell (j x) (hx : x ∈ unitCube j) : ‖g x*(1-coordinateTaper a x)‖ₑ ≤ ENNReal.ofReal (d j) := by
    rw [←ofReal_norm_eq_enorm,Real.norm_eq_abs,abs_mul]
    apply ENNReal.ofReal_le_ofReal
    have ht := Arithmetic.taper_error a x
    have hr : |1-coordinateTaper a x| ≤ 8*|a| * (n*∏ i,max 1 |x i|) := ht.trans
      (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg a))
        (radius_prod x) (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (by positivity))
    apply (mul_le_mul (hb x) hr (abs_nonneg _) (mul_nonneg hC (Finset.prod_nonneg (fun i _ => v_nonneg _)))).trans
    have hp : (∏ i,v (x i/L))*(∏ i,max 1 |x i|) ≤ ∏ i, A*w (j i) := by
      rw [←Finset.prod_mul_distrib]
      apply Finset.prod_le_prod₀ (fun i _ => mul_nonneg (v_nonneg _) (le_max_of_le_left zero_le_one))
      intro i _
      apply (v_weighted hL (x i)).trans (mul_le_mul_of_nonneg_left _ (by positivity))
      have h := radial_cell_dominates (envelope_antitone (by norm_num : (0:ℝ)<1/2)) _ (hx i)
      rcases le_total 0 (x i) with h'|h'
      · rwa [abs_of_nonneg h'] at h
      · rwa [abs_of_nonpos h',envelope_even] at h
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hp
    change _ ≤ Z*_
    dsimp only [Z]
    nlinarith only [mul_le_mul_of_nonneg_left hp (show 0≤8*|a| * n*C by positivity)]
  have hh := (enorm_integral_le_lintegral_enorm (μ:=μ) (fun x => g x*(1-coordinateTaper a x))).trans (cube_envelope_bound hμ hcell)
  rw [←ENNReal.ofReal_tsum_of_nonneg h₁ hd,←ENNReal.ofReal_mul (tsum_nonneg h₁),←ofReal_norm_eq_enorm,Real.norm_eq_abs] at hh
  apply ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg (tsum_nonneg h₁) hB)).mp hh).trans
  simp only [d,tsum_mul_left]
  rw [tensor_tsum (W:=w) hw.1 h₀]
  have hpow := pow_le_pow_left₀ (tsum_nonneg h₀) h7 n
  calc
    _ ≤ Z*7^n*B := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hZ) hB
    _ = _ := by unfold taperConstant Z A;rw [mul_pow];ring

#print axioms effective_taper_error
end Work2.W8
