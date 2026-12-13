module

public import Work2.W8RobustParity
public import Work2.TripleLimit
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! Appendix A. The localized sinc majorant and Lipschitz estimate give
the signed triple test's cell envelope, including its behavior at zero. -/
noncomputable section
open MeasureTheory Set
namespace Work2.W8

def gridWeight (k : ℤ) : ℝ := (1+|(k:ℝ)|)⁻¹

theorem gridWeight_pos (k : ℤ) : 0<gridWeight k := by dsimp [gridWeight]; positivity

private theorem wave_lipschitz (g : ℝ→ℝ) (hg : ∀ x, ‖deriv g x‖ ≤ 1)
    (hf : Differentiable ℝ g) (x y : ℝ) : |g x-g y| ≤ |x-y| := by
  simpa only [Real.norm_eq_abs,one_mul] using
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => hf t) (fun t _ => hg t) (Set.mem_univ y) (Set.mem_univ x)

private theorem sinc_cos_average (x : ℝ) :
    sineKernel x = ∫ t : ℝ in (0:ℝ)..1, Real.cos ((Real.pi*x)*t) := by
  by_cases h : x=0
  · subst x; simp
  have hx := mul_ne_zero Real.pi_ne_zero h
  rw [sineKernel_of_ne_zero h,intervalIntegral.integral_comp_mul_left _ hx,
    integral_cos]
  simp [div_eq_inv_mul]

theorem sinc_global_lipschitz (x y : ℝ) :
    |sineKernel x-sineKernel y| ≤ (Real.pi/2)*|x-y| := by
  have hc (s : ℝ) : Continuous (fun t : ℝ => Real.cos ((Real.pi*s)*t)) := by fun_prop
  rw [sinc_cos_average,sinc_cos_average,←intervalIntegral.integral_sub ((hc x).intervalIntegrable _ _) ((hc y).intervalIntegrable _ _),
    intervalIntegral.integral_of_le (by norm_num)]
  have habs (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      ‖Real.cos (Real.pi*x*t)-Real.cos (Real.pi*y*t)‖ ≤ t*(Real.pi*|x-y|) := by
    have h := wave_lipschitz Real.cos (by intro s; rw [Real.deriv_cos,Real.norm_eq_abs,abs_neg];exact Real.abs_sin_le_one _) Real.differentiable_cos (Real.pi*x*t) (Real.pi*y*t)
    rw [show Real.pi*x*t-Real.pi*y*t=(x-y)*(t*Real.pi) by ring,abs_mul,abs_of_nonneg (mul_nonneg ht.1.le Real.pi_pos.le)] at h
    exact h.trans_eq (by ring)
  rw [←Real.norm_eq_abs]
  calc
    _ ≤ ∫ t : ℝ in Ioc (0:ℝ) 1,t*(Real.pi*|x-y|) := by
      apply norm_integral_le_of_norm_le ((continuous_id.mul continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      exact (ae_restrict_mem measurableSet_Ioc).mono habs
    _ = _ := by
      rw [←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),intervalIntegral.integral_mul_const,integral_id]
      ring

private theorem far_lower (k : ℤ) {x : ℝ} (h : |x-(k:ℝ)| ≤ 9/8) (hk : 3≤|(k:ℝ)|) :
    1≤|x| ∧ 1+|(k:ℝ)|≤3*|x| := by
  have htri : |(k:ℝ)| ≤ |x-(k:ℝ)|+|x| := by
    have h' := abs_sub ((x:ℝ)-(k:ℝ)) x
    simpa [sub_sub_cancel_left,abs_neg] using h'
  constructor <;> linarith

theorem sinc_grid_bound (k : ℤ) (x : ℝ) (h : |x-(k:ℝ)| ≤ 9/8) :
    |sineKernel x| ≤ 3*gridWeight k := by
  by_cases hk : |k|≤2
  · have hc : |(k:ℝ)|≤2 := by exact_mod_cast hk
    apply (abs_sineKernel_le_one _).trans
    rw [gridWeight,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
    linarith
  have hk' : 3 ≤ |(k:ℝ)| := by exact_mod_cast (show (3:ℤ)≤|k| by omega)
  obtain ⟨hx,hki⟩ := far_lower k h hk'
  rw [gridWeight,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  calc
    _ ≤ |sineKernel x| * (3*|x|) := mul_le_mul_of_nonneg_left hki (abs_nonneg _)
    _ ≤ 3 := by
      have H := abs_sineKernel_mul_argument_le x
      rw [abs_mul,abs_of_pos Real.pi_pos] at H
      nlinarith [mul_le_mul_of_nonneg_right (show 1≤Real.pi from by linarith [Real.pi_gt_three]) (mul_nonneg (abs_nonneg (sineKernel x)) (abs_nonneg x))]

theorem sinc_grid_lipschitz (k : ℤ) (x y : ℝ) (hx : |x-(k:ℝ)|≤9/8)
    (hy : |y-(k:ℝ)|≤9/8) : |sineKernel x-sineKernel y| ≤ (5*gridWeight k)*|x-y| := by
  by_cases hk : |k|≤2
  · have hc : |(k:ℝ)|≤2 := by exact_mod_cast hk
    apply (sinc_global_lipschitz x y).trans
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [gridWeight,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hc Real.pi_pos.le,Real.pi_lt_d4]
  have hk' : 3 ≤ |(k:ℝ)| := by exact_mod_cast (show (3:ℤ)≤|k| by omega)
  obtain ⟨hx',hkx⟩ := far_lower k hx hk'
  obtain ⟨hy',_⟩ := far_lower k hy hk'
  have hxn : x≠0 := fun e => by rw [e,abs_zero] at hx'; linarith
  have hyn : y≠0 := fun e => by rw [e,abs_zero] at hy'; linarith
  have hs := wave_lipschitz Real.sin (by intro s; rw [Real.deriv_sin,Real.norm_eq_abs];exact Real.abs_cos_le_one _) Real.differentiable_sin (Real.pi*x) (Real.pi*y)
  rw [←mul_sub,abs_mul,abs_of_pos Real.pi_pos] at hs
  have hform : sineKernel x-sineKernel y = ((Real.sin (Real.pi*x)-Real.sin (Real.pi*y)) + (Real.sin (Real.pi*y)/(y))*(y-x))/(Real.pi*x) := by
    rw [sineKernel_of_ne_zero hxn,sineKernel_of_ne_zero hyn]
    field_simp [Real.pi_ne_zero,hxn,hyn] <;> ring
  rw [hform,abs_div,abs_mul,abs_of_pos Real.pi_pos]
  have hs' : |Real.sin (Real.pi*y)/y| ≤ 1 := by rw [abs_div,div_le_one (by linarith : 0 < |y|)]; exact (Real.abs_sin_le_one _).trans hy'
  have hab := abs_add_le (Real.sin (Real.pi*x)-Real.sin (Real.pi*y)) ((Real.sin (Real.pi*y)/y)*(y-x))
  rw [abs_mul,abs_sub_comm y x] at hab
  have hnum := hab.trans (add_le_add hs (mul_le_mul_of_nonneg_right hs' (abs_nonneg _)))
  rw [div_le_iff₀ (mul_pos Real.pi_pos (by positivity))]
  apply hnum.trans
  rw [gridWeight,←div_eq_mul_inv,show 5/(1+|(k:ℝ)|)*|x-y| * (Real.pi*|x|)=(5*|x-y| * (Real.pi*|x|))/(1+|(k:ℝ)|) by ring,
    le_div_iff₀ (by positivity)]
  have hc : (Real.pi+1)*(1+|(k:ℝ)|) ≤ 5*(Real.pi*|x|) := by
    have hh := mul_le_mul_of_nonneg_left hkx (by positivity : 0 ≤ Real.pi+1)
    nlinarith [mul_le_mul_of_nonneg_right (show 3≤2*Real.pi by linarith [Real.pi_gt_three]) (abs_nonneg x)]
  nlinarith [mul_le_mul_of_nonneg_right hc (abs_nonneg (x-y))]

/-- The real triple product, written in the two reduced differences. -/
def tripleS (u v : ℝ) := sineKernel u * sineKernel v * sineKernel (u-v)

private lemma cell_dist (k : ℤ) {u : ℝ} (hu : u ∈ Ico (k:ℝ) (k+1)) :
    |u-(k:ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩

private lemma gap_dist (i j : ℤ) {u v : ℝ}
    (hu : u ∈ Ico (i:ℝ) (i+1)) (hv : v ∈ Ico (j:ℝ) (j+1)) :
    |(u-v)-((i-j:ℤ):ℝ)| ≤ 1 := by
  rw [Int.cast_sub]
  exact abs_le.mpr ⟨by linarith [hu.1,hv.2],by linarith [hu.2,hv.1]⟩

theorem triple_cell_envelope (i j : ℤ) {u v : ℝ}
    (hu : u ∈ Ico (i:ℝ) (i+1)) (hv : v ∈ Ico (j:ℝ) (j+1)) :
    |tripleS u v| ≤ 27*gridWeight i*gridWeight j*gridWeight (i-j) := by
  rw [tripleS,abs_mul,abs_mul]
  have hq : (1:ℝ)≤9/8 := by norm_num
  have hi := sinc_grid_bound i u ((cell_dist i hu).trans hq)
  have hj := sinc_grid_bound j v ((cell_dist j hv).trans hq)
  have hk := sinc_grid_bound (i-j) (u-v) ((gap_dist i j hu hv).trans hq)
  exact (mul_le_mul (mul_le_mul hi hj (abs_nonneg _) (by nlinarith [gridWeight_pos i]))
    hk (abs_nonneg _) (by have := gridWeight_pos i; have := gridWeight_pos j; positivity)).trans_eq (by ring)

theorem triple_cell_lipschitz (i j : ℤ) {u v a b δ : ℝ} (hd : δ≤1/16)
    (hu : u ∈ Ico (i:ℝ) (i+1)) (hv : v ∈ Ico (j:ℝ) (j+1))
    (ha : |u-a|≤δ) (hb : |v-b|≤δ) :
    |tripleS u v - tripleS a b| ≤ 180*δ*gridWeight i*gridWeight j*gridWeight (i-j) := by
  let k := i-j
  have hu' := cell_dist i hu
  have hv' := cell_dist j hv
  have hk := gap_dist i j hu hv
  have had : |a-(i:ℝ)|≤9/8 := by have := abs_sub_le a u (i:ℝ); rw [abs_sub_comm a u] at this; linarith
  have hbd : |b-(j:ℝ)|≤9/8 := by have := abs_sub_le b v (j:ℝ); rw [abs_sub_comm b v] at this; linarith
  have hdiff : |(u-v)-(a-b)|≤2*δ := by
    rw [show (u-v)-(a-b)=(u-a)-(v-b) by ring]
    linarith [abs_sub (u-a) (v-b)]
  have hkd : |(a-b)-(k:ℝ)|≤9/8 := by
    have ht := abs_sub_le (a-b) (u-v) (k:ℝ)
    rw [abs_sub_comm (a-b) (u-v)] at ht
    dsimp [k] at *
    linarith
  have hq : (1:ℝ)≤9/8 := by norm_num
  have hU := sinc_grid_lipschitz i u a (hu'.trans hq) had
  have hV := sinc_grid_lipschitz j v b (hv'.trans hq) hbd
  have hK := sinc_grid_lipschitz k (u-v) (a-b) (hk.trans hq) hkd
  have su := sinc_grid_bound i a had
  have sv := sinc_grid_bound j v (hv'.trans hq)
  have sb := sinc_grid_bound j b hbd
  have sk := sinc_grid_bound k (u-v) (hk.trans hq)
  have hpI := gridWeight_pos i; have hpJ := gridWeight_pos j; have hpK := gridWeight_pos k
  have hδ : 0≤δ := (abs_nonneg _).trans ha
  have e : tripleS u v-tripleS a b =
    (sineKernel u-sineKernel a)*sineKernel v*sineKernel (u-v) +
    sineKernel a*(sineKernel v-sineKernel b)*sineKernel (u-v) +
    sineKernel a*sineKernel b*(sineKernel (u-v)-sineKernel (a-b)) := by dsimp [tripleS]; ring
  rw [e]
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  simp only [abs_mul]
  have tu : |sineKernel u-sineKernel a| ≤ 5*gridWeight i*δ := hU.trans (by gcongr)
  have tv : |sineKernel v-sineKernel b| ≤ 5*gridWeight j*δ := hV.trans (by gcongr)
  have tk : |sineKernel (u-v)-sineKernel (a-b)| ≤ 5*gridWeight k*(2*δ) := hK.trans (by gcongr)
  calc
    _ ≤ ((5*gridWeight i*δ)*(3*gridWeight j)*(3*gridWeight k)
      +(3*gridWeight i)*(5*gridWeight j*δ)*(3*gridWeight k))
      +(3*gridWeight i)*(3*gridWeight j)*(5*gridWeight k*(2*δ)) := by gcongr
    _ = _ := by dsimp only [k]; ring

theorem negative_good_triple (i j : ℤ) {u v δ : ℝ} (hd : δ≤1/16)
    (hu : u ∈ Ico (i:ℝ) (i+1)) (hv : v ∈ Ico (j:ℝ) (j+1))
    (ha : closeHalf δ u) (hb : closeHalf δ v) :
    max (-(tripleS u v)) 0 ≤ 180*δ*gridWeight i*gridWeight j*gridWeight (i-j) := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  have H := triple_cell_lipschitz i j hd hu hv ha.le hb.le
  have hs : 0 ≤ tripleS ((a:ℝ)/2) ((b:ℝ)/2) := by
    have he := halfSine_triangle_nonneg 0 a b
    have hswap : sineKernel ((b:ℝ)/2-(a:ℝ)/2) = sineKernel ((a:ℝ)/2-(b:ℝ)/2) := by rw [←neg_sub ((a:ℝ)/2) ((b:ℝ)/2),sineKernel_neg]
    simpa [hswap,tripleS,triangleKernel,halfSine,Int.cast_sub,sub_div,mul_assoc,mul_left_comm,mul_comm,abs_sub_comm] using he
  have hh := neg_abs_le (tripleS u v-tripleS ((a:ℝ)/2) ((b:ℝ)/2))
  exact max_le (by linarith) ((abs_nonneg _).trans H)

#print axioms triple_cell_envelope
#print axioms triple_cell_lipschitz
#print axioms negative_good_triple
#print axioms sinc_grid_bound
#print axioms sinc_grid_lipschitz
end Work2.W8
