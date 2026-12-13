module

public import Work2.PrimeStieltjes

@[expose] public section

/-! Full signed two-label covariance, including the sum over all prime powers. -/
noncomputable section
open Set Filter MeasureTheory ArithmeticFunction Finset
namespace Work2.Arithmetic

private theorem signed_frequency_integral {H : ℝ→ℂ} (hc : Continuous H) {U : ℝ}
    (hs : ∀ x, U≤|x| → H x=0) :
    (∫ x, ((|x|:ℝ):ℂ)*H x) = ∫ x in Set.Ioc 0 U, (x:ℂ)*(H x+H (-x)) := by
  let g := fun x : ℝ => ((|x|:ℝ):ℂ)*H x
  have hgc : Continuous g := (Complex.continuous_ofReal.comp continuous_abs).mul hc
  have hgs : HasCompactSupport g := by
    apply isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (t:=Set.Icc (-U) U) _ isClosed_Icc)
    intro x hx
    by_contra hn
    have he := hs x (le_of_not_gt (fun h => hn ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2.le⟩))
    exact hx (by simp [g,he])
  have hi : Integrable g := hgc.integrable_of_hasCompactSupport hgs
  have hneg : Integrable (fun x => g (-x)) := hi.comp_neg
  have hg := integral_add_compl (s:=Set.Ioi (0:ℝ)) measurableSet_Ioi hi
  simp only [compl_Ioi] at hg
  have hG := integral_comp_neg_Ioi 0 g
  rw [neg_zero] at hG
  rw [←hG,←integral_add hi.integrableOn hneg.integrableOn] at hg
  have hsmall := setIntegral_eq_of_subset_of_forall_diff_eq_zero («μ»:=volume) (f:=fun x => g x+g (-x)) measurableSet_Ioi
    (Set.Ioc_subset_Ioi_self : Set.Ioc 0 U ⊆ Set.Ioi 0) (fun x hx => by
      have h : U ≤ |x| := (le_of_not_ge (fun H => hx.2 ⟨hx.1,H⟩)).trans (le_abs_self _)
      simp [g,hs x h,hs (-x) (by simpa using h)])
  change (∫x,g x) = _
  rw [←hg,hsmall]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  simp [g,abs_of_nonneg hx.1.le,mul_add]

/-- All positive and negative frequency terms; a compact C¹ product of two
Fourier transforms is the input H(u) in the manuscript's B_ij. -/
theorem diagonal_signed_pairing {H H' : ℝ→ℂ} (hH : ∀ x,HasDerivAt H (H' x) x) (hc : Continuous H')
    {l U D : ℝ} (hl : 1≤l) (hU : 0≤U) (hs : ∀ x,U≤|x| → H x=0) (hD : 0≤D)
    (hbound : ∀ x∈Set.Icc (-U) U, ‖H' x‖≤D) :
    ‖(∑' m : ℕ, (diagonalWeight l m:ℂ)*(H (logFrequency l m)+H (-(logFrequency l m)))) -
      ∫ x, ((|x|:ℝ):ℂ)*H x‖ ≤ ((10*U+128)/l)*(2*D)*U := by
  let f (x : ℝ) := H x+H (-x)
  let f' (x : ℝ) := H' x-H' (-x)
  have hd (x : ℝ) : HasDerivAt f (f' x) x := by
    have h := (hH x).add ((hH (-x)).scomp x (hasDerivAt_neg' (x:=x)))
    simpa only [f,f',Pi.add_def,Function.comp_def,neg_one_smul,sub_eq_add_neg] using h
  have hf : Continuous f' := hc.sub (hc.comp continuous_neg)
  have hE : f U=0 := by simp [f,hs U (le_abs_self _),hs (-U) (by simpa using le_abs_self U)]
  have hb (x : ℝ) (hx : x∈Set.Icc 0 U) : ‖f' x‖≤2*D := by
    apply (norm_sub_le _ _).trans
    have hx' : -x∈Set.Icc (-U) U := ⟨by linarith [hx.2],by linarith [hx.1]⟩
    linarith [hbound x ⟨by linarith [hx.1],hx.2⟩,hbound (-x) hx']
  have h := diagonal_half_pairing hd hf hl hU hE (show 0≤2*D by positivity) hb
  rw [signed_frequency_integral (continuous_iff_continuousAt.mpr fun x => (hH x).continuousAt) hs,
    tsum_eq_sum (s:=diagonalAtoms l U)]
  · exact h
  · intro m hm
    by_cases hm₀ : m=0
    · simp [hm₀,diagonalWeight]
    have hp : 0<m := Nat.pos_of_ne_zero hm₀
    have hh : ⌊Real.exp (l*U)⌋₊<m := lt_of_not_ge (fun h' => hm (Finset.mem_Ioc.mpr ⟨hp,h'⟩))
    have he : Real.exp (l*U)<m := (Nat.floor_lt (Real.exp_pos _).le).mp hh
    have hlp := zero_lt_one.trans_le hl
    have hu : U < logFrequency l m := (lt_div_iff₀ hlp).mpr (by
      rw [mul_comm,Real.lt_log_iff_exp_lt (by exact_mod_cast hp : (0:ℝ)<m)];exact he)
    have hx := hu.le.trans (le_abs_self _)
    rw [hs _ hx,hs _ (by rwa [abs_neg]),add_zero,mul_zero]

#print axioms diagonal_signed_pairing
end Work2.Arithmetic
