module

public import Work2.W9TensorRates
meta import Work2.W8TaperRates
meta import Work2.W8BumpDerivatives

@[expose] public section

/-! A numerical per-box precision budget for the finite tapered Fourier sum.
Rational rounding below is an existence assertion for actual box integrals.
The precision budget itself uses natural arithmetic, independently of their values. -/
noncomputable section
open Finset Set MeasureTheory
namespace Work2.Arithmetic
open Model

def complexRat (q : ℚ×ℚ) : ℂ := ⟨q.1,q.2⟩

theorem complex_rational_approx (z : ℂ) {e : ℝ} (he : 0<e) :
    ∃ q : ℚ×ℚ, ‖z-complexRat q‖≤e := by
  obtain ⟨u,hu,hu'⟩ := exists_rat_btwn (show z.re-e/2<z.re by linarith)
  obtain ⟨v,hv,hv'⟩ := exists_rat_btwn (show z.im-e/2<z.im by linarith)
  refine ⟨(u,v),(Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  change |z.re-u|+|z.im-v|≤e
  rw [abs_of_nonneg (sub_nonneg.mpr hu'.le),abs_of_nonneg (sub_nonneg.mpr hv'.le)]
  linarith

private theorem bound_decay4 {n : ℕ} (g : Coordinates n→ℂ) {A : ℝ} (hA : 0≤A)
    (hg : ∀ x,‖g x‖ ≤ A * ∏ i,polyWeight (x i)) : weightedNorm g ≤ A*96^n := by
  have hb (j : Fin n→ℤ) : ‖cellMass g j‖ ≤ A*∏ i,tailWeight (j i) := by
    let U := (fun x => ‖g x‖*(∏ i,logWeight (j i))) '' unitCell j
    have hx (x : Coordinates n) (h : x∈unitCell j) :
        ‖g x‖*(∏ i,logWeight (j i))≤A*∏ i,tailWeight (j i) := by
      apply (mul_le_mul_of_nonneg_right (hg x) (prod_nonneg fun i _ => logWeight_nonneg _)).trans
      rw [mul_assoc,←prod_mul_distrib]
      apply mul_le_mul_of_nonneg_left _ hA
      apply prod_le_prod₀ (fun i _ => mul_nonneg (polyWeight_nonneg _) (logWeight_nonneg _))
      intro i _
      apply le_trans _ (coordinate_decay _ _ (h i))
      apply mul_le_mul_of_nonneg_right _ (logWeight_nonneg _)
      rw [Real.rpow_neg (by positivity),show (1+‖x i‖)^(3:ℝ)=(1+‖x i‖)^3 from Real.rpow_natCast _ 3,Real.norm_eq_abs,←one_div]
      unfold polyWeight
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact pow_le_pow_right₀ (by linarith [abs_nonneg (x i)]) (by decide)
    have hu : BddAbove U := ⟨_,by rintro _ ⟨x,h,rfl⟩;exact hx x h⟩
    have hn : (unitCell j).Nonempty := ⟨fun i => j i,fun i => ⟨le_rfl,by linarith⟩⟩
    obtain ⟨x,h⟩ := hn
    have h0 := (mul_nonneg (norm_nonneg (g x)) (prod_nonneg fun i _ => logWeight_nonneg (j i))).trans
      (le_csSup hu ⟨x,h,rfl⟩)
    rw [Real.norm_of_nonneg (show 0≤cellMass g j from h0)]
    exact csSup_le ((Set.nonempty_of_mem h).image _) (by rintro _ ⟨y,hy,rfl⟩;exact hx y hy)
  have hs := (product_tail_summable n).mul_left A
  have hh := (Summable.of_norm_bounded hs hb).tsum_le_tsum (fun j =>
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hb j)) hs
  rw [tsum_mul_left] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (weighted_product_mass n) hA)

def rationalQuadrature {n K : ℕ} {σ : ℝ}
    (q : ↥(retained (n:=n) K σ)→ℚ×ℚ) (x : Coordinates n) : ℂ :=
  ∑ j,complexRat (q j)*phase x (center K j.val)

def coefficientDenominator (n D boxes E : ℕ) :=
  1 + boxes * (Cutoffs.chiDecayBound 4 * D^4)^n * 96^n * E

theorem rational_coefficient_error {n K D : ℕ} (hD : 0<D) {σ : ℝ} (F : SchwartzMap (Coordinates n) ℂ)
    (q : ↥(retained (n:=n) K σ)→ℚ×ℚ) {e : ℝ} (he : 0≤e)
    (hq : ∀ j, ‖(∫ ξ in gridBox K j.val,fourier F ξ)-complexRat (q j)‖ ≤ e) :
    weightedNorm (fun x => (taper (1/(D:ℝ)) x:ℂ)*(quadrature K σ F x-rationalQuadrature q x)) ≤
      ((retained (n:=n) K σ).card:ℝ)*(((Cutoffs.chiDecayBound 4:ℝ)*(D:ℝ)^4)^n)*96^n*e := by
  let B := ((Cutoffs.chiDecayBound 4:ℝ)*(D:ℝ)^4)^n
  let m := ((retained (n:=n) K σ).card:ℝ)
  have ha : 0<1/(D:ℝ) := by positivity
  have hh : max 1 (1/(D:ℝ))⁻¹=(D:ℝ) := by simp [max_eq_right (show 1≤(D:ℝ) by exact_mod_cast hD)]
  have hp (x : Coordinates n) : ‖quadrature K σ F x-rationalQuadrature q x‖ ≤ m*e := by
    unfold quadrature rationalQuadrature
    rw [←sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc _ ≤ ∑ _j : ↥(retained (n:=n) K σ),e := by
           apply sum_le_sum
           intro j _
           rw [←sub_mul,norm_mul,phase_norm,mul_one]
           exact hq j
         _ = _ := by simp [m]
  have hB : 0≤B := by dsimp [B];positivity
  have hb := bound_decay4 (fun x => (taper (1/(D:ℝ)) x:ℂ)*(quadrature K σ F x-rationalQuadrature q x))
    (show 0≤B*(m*e) by dsimp [m];positivity) (fun x => by
      have ht := explicit_taper_decay (n:=n) ha x
      rw [hh] at ht
      rw [norm_mul]
      apply (mul_le_mul ht (hp x) (norm_nonneg _) (by positivity)).trans_eq
      dsimp [B,polyWeight];ring)
  exact hb.trans_eq (by dsimp [B,m];ring)

theorem retained_card_upper (n K : ℕ) (σ : ℝ) : (retained (n:=n) K σ).card≤(4*K+1)^n := by
  apply (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
  simp only [gridKeys,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
  congr 1
  rw [Int.card_Icc];omega

theorem rational_coefficient_budget {n K D E : ℕ} (hD : 0<D) (hE : 0<E) {σ : ℝ}
    (F : SchwartzMap (Coordinates n) ℂ) :
    let M := (4*K+1)^n
    let N := coefficientDenominator n D M E
    ∃ q : ↥(retained (n:=n) K σ)→ℚ×ℚ,
      (∀ j,‖(∫ ξ in gridBox K j.val,fourier F ξ)-complexRat (q j)‖ ≤ 1/(N:ℝ)) ∧
      weightedNorm (fun x => (taper (1/(D:ℝ)) x:ℂ)*(quadrature K σ F x-rationalQuadrature q x)) < 1/(E:ℝ) := by
  intro M N
  have hn : 0<N := by dsimp [N,coefficientDenominator];omega
  have he : 0<1/(N:ℝ) := by positivity
  choose q hq using fun j : ↥(retained (n:=n) K σ) =>
    complex_rational_approx (∫ ξ in gridBox K j.val,fourier F ξ) he
  refine ⟨q,hq,(rational_coefficient_error hD F q he.le hq).trans_lt ?_⟩
  rw [mul_one_div,div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  apply lt_of_le_of_lt (b:=(M:ℝ)*((Cutoffs.chiDecayBound 4:ℝ)*D^4)^n*96^n*E)
  · gcongr;exact_mod_cast retained_card_upper n K σ
  change (M:ℝ)*((Cutoffs.chiDecayBound 4:ℝ)*D^4)^n*96^n*E<(N:ℝ)
  exact_mod_cast (show M*(Cutoffs.chiDecayBound 4*D^4)^n*96^n*E<N by dsimp [N,coefficientDenominator];omega)

private theorem weighted_norm_congr {n : ℕ} {f g : Coordinates n→ℂ}
    (hh : ∀ x,‖f x‖=‖g x‖) : weightedNorm f=weightedNorm g := by
  unfold weightedNorm;apply tsum_congr;intro j
  simp only [cellMass,hh]

private theorem rational_error_split {n K : ℕ} {a σ : ℝ} (F : SchwartzMap (Coordinates n) ℂ)
    (q : ↥(retained (n:=n) K σ)→ℚ×ℚ)
    (ht : ∀ j : ↥(retained (n:=n) K σ), ∃ G : SchwartzMap (Coordinates n) ℂ,
      StrictTest G ∧ ∀ x,G x=∏ i,modulation (center K j.val i) (x i)*(Cutoffs.chi (a*x i):ℂ)) :
    weightedNorm (fun x => F x-(taper a x:ℂ)*rationalQuadrature q x) ≤
      weightedNorm (fun x => F x-(taper a x:ℂ)*quadrature K σ F x) +
      weightedNorm (fun x => (taper a x:ℂ)*(quadrature K σ F x-rationalQuadrature q x)) := by
  choose G _ hG using ht
  let R := ↥(retained (n:=n) K σ)
  let c (j : R) := ∫ u in gridBox K j.val,fourier F u
  let r (j : R) := complexRat (q j)
  let Q (b : R→ℂ) : SchwartzMap (Coordinates n) ℂ := ∑ j,b j • G j
  have hQ (b : R→ℂ) (x : Coordinates n) : Q b x=(taper a x:ℂ)*∑ j,b j*phase x (center K j.val) := by
    let ev : SchwartzMap (Coordinates n) ℂ →+ ℂ := ⟨⟨fun S => S x,rfl⟩,fun _ _ => rfl⟩
    change ev (∑ j,b j • G j)=_
    rw [map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro j _
    change b j*(G j x)=_
    simp only [hG,prod_mul_distrib,←coordinate_phase_product]
    simp [taper];ring
  have hq (x) : Q c x=(taper a x:ℂ)*quadrature K σ F x := hQ c x
  have hr (x) : Q r x=(taper a x:ℂ)*rationalQuadrature q x := hQ r x
  have H := norm_sub_le (F-Q c) (Q r-Q c)
  calc _ = weightedNorm ((F-Q c)-(Q r-Q c)) := weighted_norm_congr (fun x => by
         change ‖_‖=‖(F x-Q c x)-(Q r x-Q c x)‖;rw [hr];congr 1;ring)
       _ ≤ _ := H
       _ = _ := by
         congr 1
         · exact weighted_norm_congr (fun x => by change ‖F x-Q c x‖=_;rw [hq])
         · exact weighted_norm_congr (fun x => by
             change ‖Q r x-Q c x‖=_;rw [norm_sub_rev,hr,hq,mul_sub])

/-- With the cutoff and mesh obtained at twice the requested accuracy,
the rounded finite synthesis still approximates the test in the weighted norm. -/
theorem rational_tensor_approximation {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ)
    (H B S E : ℕ) (hS : 0<S) (hE : 0<E)
    (hF : ∀ x,‖F x‖≤(H:ℝ)*∏ i,(1+‖x i‖)^(-(4:ℝ)))
    (hB : (∫ u,‖fourier F u‖)≤(B:ℝ))
    (hmargin : ∀ ξ∈Function.support (fourier F),bandwidth ξ≤2-1/(S:ℝ)) :
    let D := taperDenominator n H S (2*E)
    let K := meshDenominator n H B S (2*E)
    let N := coefficientDenominator n D ((4*K+1)^n) (2*E)
    ∃ q : ↥(retained (n:=n) K (1/S))→ℚ×ℚ,
      (∀ j,‖(∫ ξ in gridBox K j.val,fourier F ξ)-complexRat (q j)‖ ≤ 1/(N:ℝ)) ∧
      weightedNorm (fun x => F x-(taper (1/(D:ℝ)) x:ℂ)*rationalQuadrature q x) < 1/(E:ℝ) := by
  intro D K N
  have h2E : 0<2*E := by omega
  have hD : 0<D := by dsimp [D,taperDenominator];omega
  obtain ⟨ht,hclose⟩ := explicit_tensor_approximation F H B S (2*E) hS h2E hF hB hmargin
  obtain ⟨q,hq,he⟩ := rational_coefficient_budget (K:=K) (σ:=1/(S:ℝ)) hD h2E F
  refine ⟨q,hq,(rational_error_split F q ht).trans_lt ?_⟩
  have hs := add_lt_add hclose he
  apply hs.trans_eq
  push_cast;ring

#eval coefficientDenominator 1 2 9 2
#print axioms rational_coefficient_error
#print axioms rational_coefficient_budget
#print axioms rational_tensor_approximation
end Work2.Arithmetic
