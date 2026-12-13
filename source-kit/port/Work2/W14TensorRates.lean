module
public import Work2.W14TensorBounds
public import Work2.W13PhysicalDensity
@[expose] public section

/-! Two quantitative tensor approximations from the same data. The weighted
cell statement applies W9 unchanged. The stronger physical-space statement
spends one additional power of the taper to avoid any cell averaging loss. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Finset
namespace Work2.Arithmetic
open Model

def physicalTaper (n : ℕ) (K σ : ℚ) (E : ℕ) : ℕ :=
  1+2*n*tensorS σ+2*(8*tensorH K*n)*E

def physicalMesh (n : ℕ) (K σ : ℚ) (E : ℕ) : ℕ :=
  let D := physicalTaper n K σ E
  let C := (Cutoffs.chiDecayBound 5*D^5)^n*8*tensorB n K*n
  1+n*tensorS σ+C*n*E

noncomputable section
variable {n : ℕ} {K σ : ℚ}

def TensorCellRate (F : SchwartzMap (Coordinates n) ℂ) (K σ : ℚ) (E : ℕ) : Prop :=
  let a := 1/(taperDenominator n (tensorH K) (tensorS σ) E:ℝ)
  let M := meshDenominator n (tensorH K) (tensorB n K) (tensorS σ) E
  (∀ j : ↥(retained (n:=n) M (1/tensorS σ)), ∃ G : SchwartzMap (Coordinates n) ℂ,
    StrictTest G ∧ ∀ x, G x=∏ i,(modulation (center M j.val i) (x i)*(Cutoffs.chi (a*x i):ℂ))) ∧
  weightedNorm (fun x => F x-(taper a x:ℂ)*quadrature M (1/tensorS σ) F x) < 1/(E:ℝ)

theorem tensor_cell_rate (F : SchwartzMap (Coordinates n) ℂ) (hK : 0 ≤ K)
    (hF : ∀ x, ‖F x‖ ≤ (K:ℝ)*∏ i,(1+‖x i‖)^(-(6:ℝ))) (hσ : 0 < σ)
    (hm : ∀ ξ ∈ Function.support (fourier F), bandwidth ξ ≤ 2-(σ:ℝ))
    (E : ℕ) (hE : 0<E) : TensorCellRate F K σ E := by
  obtain ⟨hS,hH,hB,hs⟩ := tensor_rate_inputs F hK hF hσ hm
  exact explicit_tensor_approximation F _ _ _ E hS hE hH hB hs

theorem physical_mesh_sizes (n : ℕ) (K : ℚ) (hσ : 0 < σ) (E : ℕ) :
    let D := physicalTaper n K σ E
    let M := physicalMesh n K σ E
    0<D ∧ 0<M ∧ n/(2*(M:ℝ))+n*(1/(D:ℝ)) < 1/(tensorS σ:ℝ) := by
  intro D M
  have hD : 0<D ∧ 2*n*tensorS σ<D := by dsimp [D,physicalTaper];omega
  have hM : 0<M ∧ n*tensorS σ<M := by dsimp [M,physicalMesh];omega
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD.1
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM.1
  have hs : 0 < (tensorS σ:ℝ) := by exact_mod_cast (tensorS_spec hσ).1
  refine ⟨hD.1,hM.1,?_⟩
  have h₁ : (n:ℝ)/(2*M)<1/(2*tensorS σ) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hh : (n:ℝ)*tensorS σ<M := by exact_mod_cast hM.2
    linarith
  have h₂ : (n:ℝ)*(1/(D:ℝ))<1/(2*tensorS σ) := by
    rw [mul_one_div,div_lt_div_iff₀ hd (by positivity)]
    have hh : 2*(n:ℝ)*tensorS σ<D := by exact_mod_cast hD.2
    linarith
  convert add_lt_add h₁ h₂ using 1
  ring

private theorem physical_taper_bound {D : ℕ} (hD : 0 < D) (x : Coordinates n) :
    ‖(taper (1/(D:ℝ)) x:ℂ)‖ ≤ ((Cutoffs.chiDecayBound 5:ℝ)*D^5)^n *
      ∏ i,(1/(1+|x i|)^5) := by
  have ha : 0<1/(D:ℝ) := by positivity
  have ha' : max 1 (1/(D:ℝ))⁻¹=(D:ℝ) := by
    rw [one_div,inv_inv,max_eq_right (by exact_mod_cast hD)]
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (taper_range _ x).1]
  let A := (Cutoffs.chiDecayBound 5:ℝ)*D^5
  calc
    _ ≤ ∏ i,A*(1/(1+|x i|)^5) := prod_le_prod₀ (fun i _ => Cutoffs.chi_nonneg _) (fun i _ => by
        simpa only [mul_one_div,A,ha'] using Cutoffs.chi_scaled_decay 5 ha (x i))
    _ = _ := by rw [prod_mul_distrib]; simp only [A,prod_const,card_univ,Fintype.card_fin]

private theorem taper_budget (n : ℕ) (K σ : ℚ) {E : ℕ} (he : 0<E) :
    (2*Real.pi*(tensorH K:ℝ)*n)*(1/(physicalTaper n K σ E:ℝ)) < 1/(2*(E:ℝ)) := by
  let D := physicalTaper n K σ E
  have hd : 0 < D ∧ 2*(8*tensorH K*n)*E < D := by dsimp [D,physicalTaper];omega
  have hh : 2*(8*(tensorH K:ℝ)*n)*E < (D:ℝ) := by exact_mod_cast hd.2
  have hp : 0 < (D:ℝ) := by exact_mod_cast hd.1
  refine lt_of_le_of_lt (b:=(8*(tensorH K:ℝ)*n)*(1/(D:ℝ))) ?_ ?_
  · change _ * (1/(D:ℝ)) ≤ _
    gcongr
    linarith [Real.pi_lt_four]
  · rw [mul_one_div,div_lt_div_iff₀ hp (by positivity)]
    linarith

private theorem quadrature_budget (n : ℕ) (K σ : ℚ) {E : ℕ} (he : 0<E)
    {b : ℝ} (hb : 0≤b) (hB : b ≤ (tensorB n K:ℝ)) :
    let D := physicalTaper n K σ E
    let M := physicalMesh n K σ E
    (((Cutoffs.chiDecayBound 5:ℝ)*D^5)^n*2*Real.pi*b*n)*(n/(2*(M:ℝ))) < 1/(2*(E:ℝ)) := by
  intro D M
  let A := ((Cutoffs.chiDecayBound 5:ℝ)*D^5)^n
  let C := (Cutoffs.chiDecayBound 5*D^5)^n*8*tensorB n K*n
  have hM : 0 < M ∧ C*n*E<M := by dsimp [M,physicalMesh,D,C];omega
  have hp : 0 < (M:ℝ) := by exact_mod_cast hM.1
  have ha : 0 ≤ A := by dsimp [A]; positivity
  have hpi : A*2*Real.pi≤A*8 := by
    nlinarith [mul_le_mul_of_nonneg_left Real.pi_lt_four.le ha]
  have hc : (C:ℝ) = A*8*(tensorB n K:ℝ)*n := by simp only [C,A,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  refine lt_of_le_of_lt (b:=(C:ℝ)*(n/(2*(M:ℝ)))) ?_ ?_
  · change (A*2*Real.pi*b*n)*_ ≤ _
    rw [hc]
    gcongr
  · rw [←mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity)]
    have h : (C:ℝ)*n*E<M := by exact_mod_cast hM.2
    linarith

theorem physical_product_rate (F : SchwartzMap (Coordinates n) ℂ) (hK : 0 ≤ K)
    (hF : ∀ x, ‖F x‖ ≤ (K:ℝ)*∏ i,(1+‖x i‖)^(-(6:ℝ))) (hσ : 0 < σ)
    (hm : ∀ ξ ∈ Function.support (fourier F), bandwidth ξ ≤ 2-(σ:ℝ))
    (E : ℕ) (hE : 0<E) :
    let D := physicalTaper n K σ E
    let M := physicalMesh n K σ E
    ∀ x, ‖F x-(taper (1/(D:ℝ)) x:ℂ)*quadrature M (1/tensorS σ) F x‖ ≤
      1/(E:ℝ)*∏ i,(1+‖x i‖)^(-(4:ℝ)) := by
  intro D M x
  obtain ⟨hS,_,hB,hs⟩ := tensor_rate_inputs F hK hF hσ hm
  obtain ⟨hd,hM,_⟩ := physical_mesh_sizes n K hσ E
  let a := 1/(D:ℝ)
  have ha : 0<a := by dsimp [a,D];positivity
  have h5 (y : Coordinates n) : ‖F y‖ ≤ (tensorH K:ℝ)*∏ i,(1+‖y i‖)^(-(5:ℝ)) := by
    refine (hF y).trans (mul_le_mul ?_ ?_ (prod_nonneg (fun _ _ => by positivity)) (by positivity))
    · exact_mod_cast Nat.le_ceil K
    · exact prod_le_prod₀ (fun _ _ => by positivity)
        (fun _ _ => Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg _))
          (by norm_num))
  have ht := ProductApproximation.cutoff_error_bound_of_decay F (Nat.cast_nonneg _) h5 a x
  rw [abs_of_pos ha] at ht
  have hq := ProductApproximation.tapered_quadrature_bound_of_decay F
    (by positivity) (by positivity) (physical_taper_bound hd) hs M hM x
  have hsmall := add_lt_add (taper_budget n K σ hE)
    (quadrature_budget n K σ hE (integral_nonneg (fun _ => norm_nonneg _)) hB)
  rw [show (1:ℝ)/(2*E)+1/(2*E)=1/E by ring] at hsmall
  have h4 (y : ℝ) : (1+‖y‖)^(-(4:ℝ)) = ProductApproximation.decay 4 y := by
    rw [Real.norm_eq_abs,Real.rpow_neg (by positivity),ProductApproximation.decay,one_div]
    exact congrArg Inv.inv (Real.rpow_natCast _ 4)
  simp only [h4]
  rw [show F x-(taper (1/(D:ℝ)) x:ℂ)*quadrature M (1/tensorS σ) F x =
    (F x-(taper a x:ℂ)*F x)-(taper a x:ℂ)*(quadrature M (1/tensorS σ) F x-F x)
    by unfold a;ring]
  refine (_root_.norm_sub_le _ _).trans ((add_le_add ht hq).trans ?_)
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right hsmall.le (prod_nonneg fun _ _ => by
    unfold ProductApproximation.decay; positivity)

#print axioms tensor_cell_rate
#print axioms physical_mesh_sizes
#print axioms physical_product_rate
end
end Work2.Arithmetic
