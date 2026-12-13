module
public import Work2.TensorLimit
public import Work2.W9SignedPhysical
@[expose] public section
/-! The W9 mesh argument in the stronger pointwise product norm used by
the physical moment bound. One extra power of decay absorbs the first moment. -/
noncomputable section
open Set Finset MeasureTheory Filter
open scoped Topology
namespace Work2.Arithmetic
open Model
namespace ProductApproximation

def decay (k : ℕ) (t : ℝ) := 1/(1+|t|)^k
private theorem decay_nonneg (k : ℕ) (t : ℝ) : 0 ≤ decay k t := by unfold decay; positivity
private theorem decay_rpow (k : ℕ) (t : ℝ) : (1+‖t‖)^(-(k:ℝ)) = decay k t := by
  rw [Real.norm_eq_abs,Real.rpow_neg (by positivity),Real.rpow_natCast,decay,one_div]

private theorem first_moment {n : ℕ} (x : Coordinates n) :
    (∑ i, |x i|) * (∏ i, decay 5 (x i)) ≤ n * ∏ i, decay 4 (x i) := by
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
    _ ≤ (n * ∏ i, (1+|x i|)) * ∏ i, decay 5 (x i) :=
      mul_le_mul_of_nonneg_right hh (prod_nonneg fun _ _ => decay_nonneg _ _)
    _ = _ := by
      rw [mul_assoc,← prod_mul_distrib]
      congr 1
      apply prod_congr rfl
      intro i _
      unfold decay
      field_simp

theorem cutoff_error_bound_of_decay {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) {K : ℝ} (hK : 0≤K)
    (hF : ∀ x, ‖F x‖≤K*∏ i,(1+‖x i‖)^(-(5:ℝ))) (a : ℝ) :
    ∀ x, ‖F x - (taper a x:ℂ)*F x‖ ≤
      (2*Real.pi*K*n)*|a| * ∏ i, decay 4 (x i) := by
  have he (x : Coordinates n) : ‖F x - (taper a x:ℂ)*F x‖ ≤
      (2*Real.pi* |a| * K*n) * ∏ i, decay 4 (x i) := by
    rw [← one_sub_mul, norm_mul]
    have hw : ‖(1:ℂ)-(taper a x:ℂ)‖ = |1-taper a x| := by
      rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    rw [hw]
    have hh := mul_le_mul (taper_error a x) (hF x) (norm_nonneg _) (by positivity)
    calc
      _ ≤ (2*Real.pi* |a| * (∑ i,|x i|))*(K*∏ i, decay 5 (x i)) := by simpa only [← decay_rpow, Nat.cast_ofNat] using hh
      _ = (2*Real.pi* |a| * K)*((∑ i,|x i|)*∏ i, decay 5 (x i)) := by ring
      _ ≤ _ := by rw [mul_assoc (2*Real.pi* |a| * K) (n:ℝ)]; exact mul_le_mul_of_nonneg_left (first_moment x) (by positivity)

  intro x
  exact (he x).trans_eq (by ring)

theorem tapered_quadrature_bound_of_decay {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ)
    {σ a A : ℝ} (hσ : 0≤σ) (hA : 0≤A)
    (hd : ∀ x : Coordinates n, ‖(taper a x:ℂ)‖≤A*∏ i, (1/(1+|x i|)^5))
    (hF : ∀ ξ∈Function.support (fourier F), bandwidth ξ≤2-σ) (K : ℕ) (hK : 0<K) :
    ∀ x, ‖(taper a x:ℂ)*(quadrature K σ F x-F x)‖ ≤
      (A*2*Real.pi*(∫ u, ‖fourier F u‖)*n) * (n/(2*(K:ℝ))) * ∏ i, decay 4 (x i) := by
  let B := ∫ u, ‖fourier F u‖
  have hB : 0≤B := MeasureTheory.integral_nonneg (fun _ => norm_nonneg _)
  let h := (n:ℝ)/(2*(K:ℝ))
  have hh : 0≤h := by dsimp [h];positivity
  have he (x : Coordinates n) : ‖(taper a x:ℂ)*(quadrature K σ F x-F x)‖ ≤
      (A*2*Real.pi*B*h*n)*∏ i,decay 4 (x i) := by
    have hnorm : ‖x‖≤∑ i,|x i| := by
      apply (pi_norm_le_iff_of_nonneg (sum_nonneg (fun _ _ => abs_nonneg _))).2
      intro i;exact single_le_sum (fun j _ => abs_nonneg (x j)) (mem_univ i)
    rw [norm_mul]
    have hq := quadrature_error hK hσ F hF x
    have hq' : ‖quadrature K σ F x - F x‖ ≤ 2*Real.pi*(∑ i, |x i|)*h*B :=
      hq.trans (by change 2*Real.pi*‖x‖*h*B ≤ _;gcongr)
    have hb := mul_le_mul (hd x) hq' (norm_nonneg _) (mul_nonneg hA (prod_nonneg fun _ _ => decay_nonneg _ _))
    calc
      _ ≤ (A*∏ i, decay 5 (x i))*(2*Real.pi*(∑ i,|x i|)*h*B) := hb
      _ = (A*2*Real.pi*B*h)*((∑ i,|x i|)*∏ i,decay 5 (x i)) := by ring
      _ ≤ _ := by rw [mul_assoc (A*2*Real.pi*B*h) (n:ℝ)];exact mul_le_mul_of_nonneg_left (first_moment x) (by positivity)

  intro x
  exact (he x).trans_eq (by dsimp [B,h];ring)

theorem cutoff_error_bound {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, ∀ x, ‖F x - (taper a x:ℂ)*F x‖ ≤
      C*|a| * ∏ i, decay 4 (x i) := by
  obtain ⟨K,hK,hF⟩ := schwartz_product_decay F 5
  exact ⟨_,by positivity,cutoff_error_bound_of_decay F hK hF⟩

theorem tapered_quadrature_bound {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ)
    {σ a : ℝ} (hσ : 0≤σ) (ha : 0<a)
    (hF : ∀ ξ∈Function.support (fourier F), bandwidth ξ≤2-σ) :
    ∃ C : ℝ, 0≤C ∧ ∀ K : ℕ, 0<K → ∀ x,
      ‖(taper a x:ℂ)*(quadrature K σ F x-F x)‖ ≤ C * (n/(2*(K:ℝ))) * ∏ i,decay 4 (x i) := by
  obtain ⟨G,hG,_⟩ := Band.taperSchwartz (n:=n) ha
  obtain ⟨A,hA,hp⟩ := schwartz_product_decay G 5
  have hd (x : Coordinates n) : ‖(taper a x:ℂ)‖≤A*∏ i,(1/(1+|x i|)^5) := by
    have he : (taper a x:ℂ)=G x := by rw [hG];simp [taper]
    rw [he]
    change ‖G x‖≤A*∏ i,decay 5 (x i)
    simpa only [←decay_rpow,Nat.cast_ofNat] using hp x
  have hB : 0≤∫u,‖fourier F u‖ := integral_nonneg (fun _ => norm_nonneg _)
  exact ⟨_,by positivity,tapered_quadrature_bound_of_decay F hσ hA hd hF⟩

theorem cutoff_and_mesh {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ)
    {σ ε : ℝ} (hσ : 0<σ) (hε : 0<ε)
    (hF : ∀ ξ∈Function.support (fourier F), bandwidth ξ≤2-σ) :
    ∃ (a : ℝ) (K : ℕ), 0<a ∧ 0<K ∧ n/(2*(K:ℝ))+n*a < σ ∧
      ∀ x, ‖F x-(taper a x:ℂ)*quadrature K σ F x‖ ≤ ε * ∏ i,(1+‖x i‖)^(-(4:ℝ)) := by
  obtain ⟨C,hC,hc⟩ := cutoff_error_bound F
  let a := min (ε/(4*(C+1))) (σ/(4*((n:ℝ)+1)))
  have ha : 0<a := lt_min (by positivity) (by positivity)
  have hCa : C*a < ε/2 := by
    have hh := (le_div_iff₀ (show (0:ℝ)<4*(C+1) by positivity)).1 (min_le_left (ε/(4*(C+1))) (σ/(4*((n:ℝ)+1))))
    change a*(4*(C+1))≤ε at hh;nlinarith
  have hna : n*a<σ/2 := by
    have hh := (le_div_iff₀ (show (0:ℝ)<4*((n:ℝ)+1) by positivity)).1 (min_le_right (ε/(4*(C+1))) (σ/(4*((n:ℝ)+1))))
    change a*(4*((n:ℝ)+1))≤σ at hh;nlinarith
  obtain ⟨D,hD,hd⟩ := tapered_quadrature_bound F hσ.le ha hF
  obtain ⟨K,hK⟩ := exists_nat_gt (max 0 (max ((n:ℝ)/σ) (D*(n:ℝ)/ε)))
  have hk' : (0:ℝ)<K := (le_max_left _ _).trans_lt hK
  have hk : 0<K := by exact_mod_cast hk'
  have hn := ((le_max_left ((n:ℝ)/σ) (D*(n:ℝ)/ε)).trans (le_max_right 0 _)).trans_lt hK
  have hDk := ((le_max_right ((n:ℝ)/σ) (D*(n:ℝ)/ε)).trans (le_max_right 0 _)).trans_lt hK
  have hn' := (div_lt_iff₀ hσ).1 hn
  have hd' := (div_lt_iff₀ hε).1 hDk
  refine ⟨a,K,ha,hk,?_,?_⟩
  · have hh : (n:ℝ)/(2*K)<σ/2 := (div_lt_iff₀ (by positivity)).2 (by linarith);linarith
  intro x
  have he : D*(n/(2*(K:ℝ))) < ε/2 := by
    rw [←mul_div_assoc]
    exact (div_lt_iff₀ (by positivity)).2 (by linarith)
  rw [show F x - (taper a x:ℂ)*quadrature K σ F x =
    (F x-(taper a x:ℂ)*F x)-(taper a x:ℂ)*(quadrature K σ F x-F x) by ring]
  apply (_root_.norm_sub_le _ _).trans
  apply (add_le_add (hc a x) (hd K hk x)).trans
  rw [←add_mul,abs_of_pos ha]
  have he' : C*a+D*(n/(2*(K:ℝ))) ≤ ε := by linarith
  simpa only [←decay_rpow,Nat.cast_ofNat] using
    mul_le_mul_of_nonneg_right he' (prod_nonneg (s:=univ) (fun i _ => decay_nonneg 4 (x i)))

end ProductApproximation

theorem physical_tensor_dense {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) (hs : StrictTest F)
    {ε : ℝ} (he : 0<ε) : ∃ (K : Type) (_ : Fintype K) (G : K → SchwartzMap (Coordinates n) ℂ)
    (c : K → ℂ), (∀ j,TensorProbe (G j)) ∧ ∀ x, ‖(F-∑ j,c j • G j) x‖ ≤ ε * ∏ i,(1+‖x i‖)^(-(4:ℝ)) := by
  obtain ⟨_,b,hb,hs'⟩ := (strictTest_iff_margin F).mp hs
  let σ := 2-b
  have hσ : 0<σ := sub_pos.mpr hb
  have hf : ∀ u∈Function.support (fourier F), bandwidth u≤2-σ := by
    intro u hu;exact (hs' u (subset_tsupport _ hu)).trans_eq (by dsimp [σ];ring)
  obtain ⟨a,k,ha,hK,hm,hclose⟩ := ProductApproximation.cutoff_and_mesh F hσ he hf
  have hG := retained_strict_tensor (n:=n) (K:=k) ha hm
  choose G hS hp using hG
  let K := ↥(retained (n:=n) k σ)
  let c := fun j : K => (∫ u in gridBox k j.val, fourier F u)
  refine ⟨K,inferInstance,G,c,?_,?_⟩
  · intro j
    refine ⟨hS j,center k j.val,a,ha,?_,hp j⟩
    have hret := (mem_filter.mp j.property).2
    simp only [Finset.sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    change bandwidth (center k j.val)+n*a<2
    linarith
  · intro x
    convert hclose x using 2
    apply congrArg (F x-·)
    let ev : SchwartzMap (Coordinates n) ℂ →+ ℂ := ⟨⟨fun S => S x,rfl⟩, fun _ _ => rfl⟩
    change ev (∑ j : K,c j • G j)=_
    rw [map_sum,quadrature,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change c j*G j x=_
    simp [hp,c,taper,Finset.prod_mul_distrib,←coordinate_phase_product];ring


#print axioms physical_tensor_dense
end Work2.Arithmetic
