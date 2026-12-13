module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Zeta23.RvM.Defs
public import Zeta23.RvM.NcountWindow
public import Work2.W12StirlingPrimitive

@[expose] public section

/-! Cumulative remainder from fixed-endpoint contour data and the Stirling field. -/
noncomputable section
open Set Filter MeasureTheory Complex
namespace Work2.Arithmetic.CountBridge
open Zeta23 Zeta23.RvM

private theorem contour_rest {C B U : ℝ} (hB1 : 1≤B) (hBU : B<U)
    (hidentity : (Ncount B U:ℝ)-(∫ t in B..U,mu t) =
      (1/Real.pi)*(halfContour (logDeriv riemannZeta) B U).im)
    (hvertical : |(∫ t in B..U,logDeriv riemannZeta (2+t*I)*I).im|≤Real.pi)
    (hB : |(∫ x in (1/2:ℝ)..2,logDeriv riemannZeta (x+B*I)).im|≤C*Real.log B)
    (hU : |(∫ x in (1/2:ℝ)..2,logDeriv riemannZeta (x+U*I)).im|≤C*Real.log U) :
    |(Ncount B U:ℝ)-(∫ t in B..U,mu t)| ≤ C*Real.log B+Real.pi+C*Real.log U := by
  rw [hidentity,abs_mul,abs_of_pos (by positivity : (0:ℝ)<1/Real.pi)]
  apply (mul_le_of_le_one_left (abs_nonneg _) (by rw [div_le_one Real.pi_pos];linarith [Real.pi_gt_three])).trans
  let x := (∫ t in (1/2:ℝ)..2,logDeriv riemannZeta (t+B*I)).im
  let y := ((∫ t in B..U,logDeriv riemannZeta (2+t*I))*I).im
  let z := (∫ t in (1/2:ℝ)..2,logDeriv riemannZeta (t+U*I)).im
  change |x+y-z|≤_
  have he : |y|≤Real.pi := by
    dsimp only [y]
    rw [← intervalIntegral.integral_mul_const (μ:=volume) I (fun t:ℝ=>logDeriv riemannZeta (2+t*I))]
    exact hvertical
  calc |x+y-z| ≤ |x+y|+|z| := abs_sub (x+y) z
       _ ≤ (|x|+|y|)+|z| := add_le_add (abs_add_le x y) le_rfl
       _ ≤ _ := add_le_add (add_le_add hB he) hU

theorem cumulative_fixed_height (hΓ : GammaFacts) {B C D M A T : ℝ}
    (hB8 : 8≤B) (hgB : GoodHeight B) (hT : B<T)
    (goodHeight : ∀ a : ℝ,∃ u∈Icc a (a+1),GoodHeight u)
    (hB : ∀ t : ℝ,B≤t → GoodHeight t →
       |(∫ x in (1/2:ℝ)..2,logDeriv riemannZeta (x+t*I)).im|≤C*Real.log t)
    (hVert : ∀ b u : ℝ,|(∫ t in b..u,logDeriv riemannZeta (2+t*I)*I).im|≤Real.pi)
    (identity : ∀ {b u : ℝ}, 1≤b → b<u → GoodHeight b → GoodHeight u →
       (Ncount b u:ℝ)-(∫ t in b..u,mu t)=(1/Real.pi)*(halfContour (logDeriv riemannZeta) b u).im)
    (hD : ∀ t : ℝ,1≤|t| → |mu t-(1/(2*Real.pi))*Real.log (|t|/(2*Real.pi))|≤D/t^2)
    (hM0 : 0<M) (hM : ∀ t : ℝ,1≤t → |mu t|≤M*Real.log (t+3))
    (hA1 : 1≤A) (hA : ∀ t : ℝ,(Ncount t (t+1):ℝ)≤A*Real.log (|t|+3)) :
    |(Ncount 0 T:ℝ)-countMain T| ≤
      (|(Ncount 0 B:ℝ)-countMain B|+|C| *Real.log B+Real.pi+|D|/B+2*|C|+2*M+2*A)*Real.log T := by
  have hB1 : 1≤B := by linarith
  have hBlog := Real.log_nonneg hB1
  let anchor := |(Ncount 0 B:ℝ)-countMain B|+|C| *Real.log B+Real.pi+|D|/B
  have hposB : 0<B := by linarith
  have hanchor : 0≤anchor := by dsimp [anchor]; positivity
  let K := anchor+2*|C|+2*M+2*A
  have hA0 : 0≤A := zero_le_one.trans hA1
  obtain ⟨U,hU,hgU⟩ := goodHeight T
  have hTU := hU.1
  have hBU := hT.trans_le hTU
  have ht0 : 0<T := by linarith
  have hl1 : 1≤Real.log T := by
    rw [←Real.log_exp 1];exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
  have hg (z : ℝ) (hz : 0<z) (hzu : z≤T^2) : Real.log z≤2*Real.log T := by
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log hz hzu
  have hu : Real.log U≤2*Real.log T := hg U (ht0.trans_le hTU) (by nlinarith [hU.2])
  have hum : Real.log (U+3)≤2*Real.log T := hg _ (by linarith) (by nlinarith [hU.2])
  have halog := hg (T+3) (by linarith) (by nlinarith)
  have hcorr := contour_rest hB1 hBU (identity hB1 hBU hgB hgU) (hVert B U) (hB B le_rfl hgB) (hB U hBU.le hgU)
  have hgamma := integral_stirling_error mu hΓ.smooth.continuous (C:=D)
    (fun t ht => by simpa only [abs_of_nonneg (zero_le_one.trans ht),countDerivative,one_div,div_eq_inv_mul,mul_one] using hD t (by simpa only [abs_of_nonneg (zero_le_one.trans ht)] using ht))
    hB1 hT.le
  have hmu : |∫ t in T..U,mu t| ≤ M*(2*Real.log T) := by
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a:=T) (b:=U) (C:=M*(2*Real.log T)) (f:=mu) (by
      intro x hx;rw [uIoc_of_le hTU] at hx
      rw [Real.norm_eq_abs]
      exact (hM _ (by linarith [hx.1])).trans (mul_le_mul_of_nonneg_left
        ((Real.log_le_log (by linarith [hx.1]) (by linarith [hx.2] : x+3≤U+3)).trans hum) hM0.le))
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hTU)] at hi
    exact hi.trans (mul_le_of_le_one_right (by positivity) (by linarith [hU.2]))
  have hsmall : (Ncount T U:ℝ) ≤ A*(2*Real.log T) := by
    have hsub : (Ncount T U:ℝ)≤(Ncount T (T+1):ℝ) := by exact_mod_cast Zeta23.Ncount_mono le_rfl hU.2
    have e := hA T
    rw [abs_of_pos ht0] at e
    exact hsub.trans (e.trans (mul_le_mul_of_nonneg_left halog hA0))
  have add1 := Zeta23.Ncount_add (zero_le_one.trans hB1) hT.le
  have add2 := Zeta23.Ncount_add hT.le hTU
  have hsum : (Ncount 0 T:ℝ)=(Ncount 0 B:ℝ)+(Ncount B T:ℝ) := by exact_mod_cast add1
  have hsum' : (Ncount B U:ℝ)=(Ncount B T:ℝ)+(Ncount T U:ℝ) := by exact_mod_cast add2
  have hi := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hΓ.smooth.continuous.intervalIntegrable B T)
      (hΓ.smooth.continuous.intervalIntegrable T U)
  have hlogU := Real.log_nonneg (hB1.trans hBU.le)
  have hcB := mul_le_mul_of_nonneg_right (le_abs_self C) hBlog
  have hcU := (mul_le_mul_of_nonneg_right (le_abs_self C) hlogU).trans (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
  have hanchor' := le_mul_of_one_le_right hanchor hl1
  apply abs_le.mpr
  dsimp [anchor] at hanchor'
  obtain ⟨h₁,h₂⟩ := abs_le.mp hcorr
  obtain ⟨h₃,h₄⟩ := abs_le.mp hgamma
  obtain ⟨h₅,h₆⟩ := abs_le.mp hmu
  have hz := Nat.cast_nonneg (α:=ℝ) (Ncount T U)
  constructor <;> nlinarith only [hsum,hsum',hi,h₁,h₂,h₃,h₄,h₅,h₆,hanchor',hcB,hcU,hsmall,hz,
    neg_abs_le ((Ncount 0 B:ℝ)-countMain B),le_abs_self ((Ncount 0 B:ℝ)-countMain B)]

theorem cumulative_log_remainder_of_contour (hΓ : GammaFacts)
    (goodHeight : ∀ a : ℝ,∃ u∈Icc a (a+1),GoodHeight u)
    (hBack : ∃ C B : ℝ,∀ t : ℝ,B≤t → GoodHeight t →
       |(∫ x in (1/2:ℝ)..2,logDeriv riemannZeta (x+t*I)).im|≤C*Real.log t)
    (hVert : ∀ b u : ℝ,|(∫ t in b..u,logDeriv riemannZeta (2+t*I)*I).im|≤Real.pi)
    (identity : ∀ {b u : ℝ}, 1≤b → b<u → GoodHeight b → GoodHeight u →
       (Ncount b u:ℝ)-(∫ t in b..u,mu t)=(1/Real.pi)*(halfContour (logDeriv riemannZeta) b u).im)
    (muLog : ∃ M : ℝ,0<M ∧ ∀ t : ℝ,1≤t → |mu t|≤M*Real.log (t+3))
    (localCount : ∃ A : ℝ,1≤A ∧ ∀ t : ℝ,(Ncount t (t+1):ℝ)≤A*Real.log (|t|+3)) :
    ∃ K : ℝ, 0≤K ∧ ∀ᶠ T : ℝ in atTop, |(Ncount 0 T:ℝ)-countMain T|≤K*Real.log T := by
  obtain ⟨C,B₀,hB⟩ := hBack
  obtain ⟨B,hBa,hgB⟩ := goodHeight (max B₀ 8)
  have hB0 : B₀≤B := (le_max_left _ _).trans hBa.1
  have hB8 : 8≤B := (le_max_right _ _).trans hBa.1
  have hB1 : 1≤B := by linarith
  have hBlog := Real.log_nonneg hB1
  obtain ⟨D,hD⟩ := hΓ.stirling
  obtain ⟨M,hM0,hM⟩ := muLog
  obtain ⟨A,hA1,hA⟩ := localCount
  let anchor := |(Ncount 0 B:ℝ)-countMain B|+|C| *Real.log B+Real.pi+|D|/B
  have hposB : 0<B := by linarith
  have hanchor : 0≤anchor := by dsimp [anchor]; positivity
  let K := anchor+2*|C|+2*M+2*A
  have hA0 : 0≤A := zero_le_one.trans hA1
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  filter_upwards [eventually_gt_atTop B] with T hT
  exact cumulative_fixed_height hΓ hB8 hgB hT goodHeight (fun t ht => hB t (hB0.trans ht))
    hVert identity hD hM0 hM hA1 hA

#print axioms cumulative_log_remainder_of_contour
end Work2.Arithmetic.CountBridge
