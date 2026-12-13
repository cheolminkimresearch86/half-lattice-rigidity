module

public import Work2.W8ProductBand
public import Work2.W8WindowReference

@[expose] public section

/-! Strict full-coordinate cutoff tests for the ordinary difference mean
and the normalized density's second moment. -/
noncomputable section
open MeasureTheory Set Filter Finset
open scoped ENNReal
namespace Work2.Band
open Model W8 QuantWindows Cutoffs Quantitative

def markDiff (t : ℝ) (ht : 0<t) (u : ℝ) := edgePolynomial t ht u - innerPolynomial t ht u
def densityPair (L : ℝ) (x : Coordinates 2) := w (x 0/L)*w (x 1/L)

private theorem two_site_diff {t : ℝ} (ht : 0<t) (hu : t≤1/16) :
    HasBand (2*(1/2+t)) (fun x : Coordinates 2 => (markDiff t ht (x 1-x 0):ℂ)) := by
  let K := polynomialKernel t ht
  let c : Coordinates 2 := site 1 1 + site 0 (-1)
  have he (x : Coordinates 2) : (∑ k,x k*c k)=x 1-x 0 := by
    simp only [c,Pi.add_apply,mul_add,Finset.sum_add_distrib,site_eval];ring
  have hc : bandwidth c ≤ 2 := by
    have h := bandwidth_add (site (1:Fin 2) 1) (site 0 (-1));norm_num [c,site_width] at h ⊢;exact h
  have hb : Function.support (difference K) ⊆ Icc (-(1/2+t)) (1/2+t) := by
    intro u hu'
    by_contra hh
    have ha : edge K u=0 := image_eq_zero_of_notMem_tsupport (fun h => hh (by
      have H := window_support K (1/2) h;exact ⟨by linarith [H.1],H.2⟩))
    have hi : inner K u=0 := image_eq_zero_of_notMem_tsupport (fun h => hh (by
      have H := inner_support K h;exact ⟨by linarith [H.1],by linarith [H.2]⟩))
    exact hu' (by simp [difference,ha,hi])
  obtain ⟨μ,hm,hb',hr⟩ := linear_density c (difference_integrable K) (difference_nonneg K ht.le) hb
  refine ⟨μ,hm,hb'.mono (fun _ h => h.trans (by nlinarith [mul_nonneg (show 0≤1/2+t by linarith) (sub_nonneg.mpr hc)])),?_⟩
  intro x
  rw [←hr];simp only [he]
  unfold markDiff edgePolynomial innerPolynomial
  change (((inverse (window K (1/2)) _).re-(inverse (window K (1/2-2*t)) _).re : ℝ):ℂ) = _
  rw [Complex.ofReal_sub,window_real,window_real]
  exact (inverseWeight_sub (window_integrable K _) (window_integrable K _) _).symm

theorem strict_difference_pair {t a : ℝ} (ht : 0<t) (hu : t≤1/16) (ha : 0<a) (hat : a≤t/2) :
    ∃ G : SchwartzMap (Coordinates 2) ℂ, StrictTest G ∧ ∀ x,
      G x=(pairKernel (markDiff t ht) (Lscale t) x:ℂ)*∏ i, (chi (a*x i):ℂ) := by
  have hL : 0<Lscale t := by unfold Lscale;positivity
  have hh := ((v_site (0:Fin 2) hL).mul (v_site 1 hL)).mul (two_site_diff ht hu)
  have hw : HasBand (1/(4*Lscale t)+1/(4*Lscale t)+2*(1/2+t))
      (fun x : Coordinates 2 => (pairKernel (markDiff t ht) (Lscale t) x:ℂ)) := by
    simpa only [pairKernel,weightedEdge,Complex.ofReal_mul] using! hh
  apply strict_taper hw ha
  have h1 : 1≤Lscale t := by
    exact (one_le_div₀ ht).2 (by linarith : t≤10^4) |>.trans (Lscale_lower ht (by linarith))
  have h2 : 1/(4*Lscale t) ≤ 1/4 := (div_le_iff₀ (by positivity)).2 (by linarith)
  push_cast
  linarith

theorem strict_density_pair {t a : ℝ} (ht : 0<t) (hu : t≤1/16) (ha : 0<a) (hat : a≤t/2) :
    ∃ G : SchwartzMap (Coordinates 2) ℂ, StrictTest G ∧ ∀ x,
      G x=(densityPair (Lscale t) x:ℂ)*∏ i, (chi (a*x i):ℂ) := by
  have hL : 0<Lscale t := by unfold Lscale;positivity
  let b := 1/(4*Lscale t)
  have h i := (v_site (n:=2) i hL).mul (v_site i hL)
  have h' : HasBand ((b+b)+(b+b)) (fun x=> (densityPair (Lscale t) x:ℂ)) := by
    simpa only [densityPair,w,pow_two,Complex.ofReal_mul] using! (h 0).mul (h 1)
  apply strict_taper h' ha
  have h1 : 1≤Lscale t := ((one_le_div₀ ht).2 (by linarith : t≤10^4)).trans (Lscale_lower ht (by linarith))
  have h2 : b≤1/4 := (div_le_iff₀ (by positivity)).2 (by linarith)
  push_cast
  linarith

#print axioms strict_difference_pair
#print axioms strict_density_pair
end Work2.Band
