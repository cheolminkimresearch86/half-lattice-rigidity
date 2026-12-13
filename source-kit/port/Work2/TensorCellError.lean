module

public import Work2.TensorApproximation
public import Work2.WeightedCells
public import Work2.PositiveBand

@[expose] public section

/-! A summable weighted first moment majorant controls the physical cutoff error
and the uniform frequency quadrature error in the Appendix B.1 cell norm. -/
noncomputable section
open Set Finset MeasureTheory
open scoped BigOperators
namespace Work2.Arithmetic
open Model

private def decay (k : ℕ) (t : ℝ) := 1/(1+|t|)^k
private theorem decay_nonneg (k : ℕ) (t : ℝ) : 0 ≤ decay k t := by unfold decay; positivity
private theorem decay_rpow (k : ℕ) (t : ℝ) : (1+‖t‖)^(-(k:ℝ)) = decay k t := by
  rw [Real.norm_eq_abs,Real.rpow_neg (by positivity),Real.rpow_natCast,decay,one_div]

private theorem first_moment {n : ℕ} (x : Coordinates n) :
    (∑ i, |x i|) * (∏ i, decay 4 (x i)) ≤ n * ∏ i, decay 3 (x i) := by
  have hh : (∑ i, |x i|) ≤ n * (∏ i, (1+|x i|)) := by
    calc
      _ ≤ ∑ _k : Fin n, ∏ i, (1+|x i|) := by
        apply sum_le_sum
        intro i _
        exact (show |x i| ≤ 1+|x i| by linarith).trans
          (by
            calc
              1+|x i| = ∏ j : Fin n, (if j = i then 1+|x j| else 1) := by simp
              _ ≤ _ := by
                apply prod_le_prod₀
                · intro j _; split <;> positivity
                · intro j _; split <;> linarith [abs_nonneg (x j)])
      _ = _ := by simp
  calc
    _ ≤ (n * ∏ i, (1+|x i|)) * ∏ i, decay 4 (x i) :=
      mul_le_mul_of_nonneg_right hh (prod_nonneg fun _ _ => decay_nonneg _ _)
    _ = _ := by
      rw [mul_assoc,← prod_mul_distrib]
      congr 1
      apply prod_congr rfl
      intro i _
      unfold decay
      field_simp
      <;> ring

private theorem cell_majorant {n : ℕ} {F : Coordinates n → ℂ} {C : ℝ}
    (hC : 0≤C) (hF : ∀ x, ‖F x‖ ≤ C * ∏ i, decay 3 (x i)) (j : Fin n → ℤ) :
    ‖cellMass F j‖ ≤ C * ∏ i, tailWeight (j i) := by
  have hpoint (x : Coordinates n) (hx : x ∈ unitCell j) :
      ‖F x‖*(∏ i, logWeight (j i)) ≤ C*(∏ i, tailWeight (j i)) := by
    calc
      _ ≤ (C * ∏ i, decay 3 (x i)) * ∏ i, logWeight (j i) :=
        mul_le_mul_of_nonneg_right (hF x) (prod_nonneg fun _ _ => logWeight_nonneg _)
      _ ≤ _ := by
        rw [mul_assoc,← prod_mul_distrib]
        exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => mul_nonneg (decay_nonneg _ _) (logWeight_nonneg _))
          (fun i _ => by simpa only [← decay_rpow, Nat.cast_ofNat] using coordinate_decay (j i) (x i) (hx i))) hC
  let U := ((fun x => ‖F x‖ * ∏ i, logWeight (j i)) '' unitCell j)
  have hU : BddAbove U := ⟨_,by rintro _ ⟨x,hx,rfl⟩;exact hpoint x hx⟩
  have hx : (fun i => (j i:ℝ)) ∈ unitCell j := fun i => ⟨le_rfl, by linarith⟩
  have h0 := (mul_nonneg (norm_nonneg (F (fun i => (j i:ℝ)))) (prod_nonneg fun i _ => logWeight_nonneg (j i))).trans
    (le_csSup hU ⟨_,hx,rfl⟩)
  rw [Real.norm_of_nonneg (show 0≤cellMass F j from h0)]
  exact csSup_le ((Set.nonempty_of_mem hx).image _) (by rintro _ ⟨x,hx,rfl⟩;exact hpoint x hx)

def weightedNorm {n : ℕ} (F : Coordinates n → ℂ) : ℝ := ∑' j, cellMass F j

private theorem bound_norm {n : ℕ} {F : Coordinates n → ℂ} {C : ℝ}
    (hC : 0≤C) (hF : ∀ x, ‖F x‖ ≤ C * ∏ i, decay 3 (x i)) :
    weightedNorm F ≤ C * ∑' j : Fin n → ℤ, ∏ i, tailWeight (j i) := by
  have hs := (product_tail_summable n).mul_left C
  have hp := cell_majorant hC hF
  rw [← tsum_mul_left]
  exact (Summable.of_norm_bounded hs hp).tsum_le_tsum
    (fun j => (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hp j)) hs

theorem cutoff_error_bound_of_decay {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) {K : ℝ} (hK : 0≤K)
    (hF : ∀ x, ‖F x‖≤K*∏ i,(1+‖x i‖)^(-(4:ℝ))) (a : ℝ) :
    weightedNorm (fun x => F x-(taper a x:ℂ)*F x) ≤
      (2*Real.pi*K*n*(∑' j : Fin n → ℤ, ∏ i,tailWeight (j i)))*|a| := by
  let Z := ∑' j : Fin n → ℤ, ∏ i, tailWeight (j i)
  have he (x : Coordinates n) : ‖F x - (taper a x:ℂ)*F x‖ ≤
      (2*Real.pi* |a| * K*n) * ∏ i, decay 3 (x i) := by
    rw [← one_sub_mul, norm_mul]
    have hw : ‖(1:ℂ)-(taper a x:ℂ)‖ = |1-taper a x| := by
      rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    rw [hw]
    have hh := mul_le_mul (taper_error a x) (hF x) (norm_nonneg _) (by positivity)
    calc
      _ ≤ (2*Real.pi* |a| * (∑ i,|x i|))*(K*∏ i, decay 4 (x i)) := by simpa only [← decay_rpow, Nat.cast_ofNat] using hh
      _ = (2*Real.pi* |a| * K)*((∑ i,|x i|)*∏ i, decay 4 (x i)) := by ring
      _ ≤ _ := by rw [mul_assoc (2*Real.pi* |a| * K) (n:ℝ)]; exact mul_le_mul_of_nonneg_left (first_moment x) (by positivity)
  exact (bound_norm (by positivity) he).trans_eq (by ring)


theorem cutoff_error_bound {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ,
      weightedNorm (fun x => F x-(taper a x:ℂ)*F x) ≤ C*|a| := by
  obtain ⟨K,hK,hF⟩ := schwartz_product_decay F 4
  have hZ : 0≤∑' j : Fin n→ℤ,∏ i,tailWeight (j i) := tsum_nonneg (fun _ => prod_nonneg (fun i _ => by unfold tailWeight;positivity))
  exact ⟨_,by positivity,cutoff_error_bound_of_decay F hK hF⟩

/-- Weighted norm of the quadrature error after multiplication by the coordinate
taper. The constant is independent of the number of mesh subdivisions. -/
theorem tapered_quadrature_bound_of_decay {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ)
    {σ a A : ℝ} (hσ : 0≤σ) (hA : 0≤A)
    (hd : ∀ x : Coordinates n, ‖(taper a x:ℂ)‖≤A*∏ i, (1/(1+|x i|)^4))
    (hF : ∀ ξ∈Function.support (fourier F), bandwidth ξ≤2-σ) (K : ℕ) (hK : 0<K) :
    weightedNorm (fun x => (taper a x:ℂ)*(quadrature K σ F x-F x)) ≤
      (A*2*Real.pi*(∫ u, ‖fourier F u‖)*n*(∑' j : Fin n → ℤ,∏ i,tailWeight (j i))) * (n/(2*(K:ℝ))) := by
  let Z := ∑' j : Fin n → ℤ, ∏ i, tailWeight (j i)
  let B := ∫ u, ‖fourier F u‖
  have hB : 0≤B := MeasureTheory.integral_nonneg (fun _ => norm_nonneg _)
  let h := (n:ℝ)/(2*(K:ℝ))
  have hh : 0≤h := by dsimp [h];positivity
  have he (x : Coordinates n) : ‖(taper a x:ℂ)*(quadrature K σ F x-F x)‖ ≤
      (A*2*Real.pi*B*h*n)*∏ i,decay 3 (x i) := by
    have hnorm : ‖x‖≤∑ i,|x i| := by
      apply (pi_norm_le_iff_of_nonneg (sum_nonneg (fun _ _ => abs_nonneg _))).2
      intro i;exact single_le_sum (fun j _ => abs_nonneg (x j)) (mem_univ i)
    rw [norm_mul]
    have hq := quadrature_error hK hσ F hF x
    have hq' : ‖quadrature K σ F x - F x‖ ≤ 2*Real.pi*(∑ i, |x i|)*h*B :=
      hq.trans (by change 2*Real.pi*‖x‖*h*B ≤ _;gcongr)
    have hb := mul_le_mul (hd x) hq' (norm_nonneg _) (mul_nonneg hA (prod_nonneg fun _ _ => decay_nonneg _ _))
    calc
      _ ≤ (A*∏ i, decay 4 (x i))*(2*Real.pi*(∑ i,|x i|)*h*B) := hb
      _ = (A*2*Real.pi*B*h)*((∑ i,|x i|)*∏ i,decay 4 (x i)) := by ring
      _ ≤ _ := by rw [mul_assoc (A*2*Real.pi*B*h) (n:ℝ)];exact mul_le_mul_of_nonneg_left (first_moment x) (by positivity)
  exact (bound_norm (by positivity) he).trans_eq (by dsimp [Z,h];ring)
theorem tapered_quadrature_bound {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ)
    {σ a : ℝ} (hσ : 0≤σ) (ha : 0<a)
    (hF : ∀ ξ∈Function.support (fourier F), bandwidth ξ≤2-σ) :
    ∃ C : ℝ, 0≤C ∧ ∀ K : ℕ, 0<K →
      weightedNorm (fun x => (taper a x:ℂ)*(quadrature K σ F x-F x)) ≤ C * (n/(2*(K:ℝ))) := by
  obtain ⟨G,hG,_⟩ := Band.taperSchwartz (n:=n) ha
  obtain ⟨A,hA,hp⟩ := schwartz_product_decay G 4
  have hd (x : Coordinates n) : ‖(taper a x:ℂ)‖≤A*∏ i,(1/(1+|x i|)^4) := by
    have he : (taper a x:ℂ)=G x := by rw [hG];simp [taper]
    rw [he]
    change ‖G x‖≤A*∏ i,decay 4 (x i)
    simpa only [←decay_rpow,Nat.cast_ofNat] using hp x
  have hZ : 0≤∑' j : Fin n→ℤ,∏ i,tailWeight (j i) := tsum_nonneg (fun _ => prod_nonneg (fun i _ => by unfold tailWeight;positivity))
  have hB : 0≤∫u,‖fourier F u‖ := integral_nonneg (fun _ => norm_nonneg _)
  exact ⟨_,by positivity,tapered_quadrature_bound_of_decay F hσ hA hd hF⟩

end Work2.Arithmetic
