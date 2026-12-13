module

public import Work2.W8LinearCertificate
public import Work2.W8DensityPhysical

@[expose] public section

/-! A single strict pair test and the common first-intensity test certify
the fifth quantitative inequality, with no assumed sine-process law. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Work2.W8
open Model Quantitative QuantWindows Band
variable {Ω : Type*} [MeasurableSpace Ω]

theorem density_variance_from_integral {t : ℝ} (ht : 0<t) (hu : t≤1/16)
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω→Config} (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 2)
    (hc : UnitCellL4 P X) (hi : |(processIntensity P X).toReal-1|≤t^2/400)
    (h : let g := densityPair (Lscale t)
         |(∫ x,g x ∂absoluteLaw P X 2)-∫ x,g x*sineDensity x| ≤ (Lscale t)^2*t^2/200) :
    (∫ z,(windowCount (X z) (Lscale t)-1)^2 ∂P) ≤ (4*(Lscale t)^2)⁻¹ + t^2/100 := by
  let L := Lscale t
  let g := densityPair L
  have hL : 0<L := by dsimp [L,Lscale];positivity
  have h₁ : 1≤L := ((one_le_div₀ ht).2 (by linarith : t≤10^4)).trans (Lscale_lower ht (by linarith))
  change |(∫ x,g x ∂absoluteLaw P X 2)-∫ x,g x*sineDensity x|≤L^2*t^2/200 at h
  let A := ∫ x,g x ∂absoluteLaw P X 2
  let B := (∫ x,g x*sineDensity x)/L^2
  let K := ∫ u,w u^2
  let m := (processIntensity P X).toReal
  have hB : refMean w (fun _=>1) L /L=B := by
    simp only [B,g,densityPair,refMean,weightedEdge,mul_one,div_div,←sq]
  have hA : A/L^2-B≤t^2/200 := by
    have h' := div_le_div_of_nonneg_right (abs_le.mp h).2 (sq_nonneg L)
    simpa only [sub_div,show L^2*t^2/200/L^2=t^2/200 by field_simp [hL.ne'] <;> ring] using h'
  have hR := density_reference_variance hL
  rw [hB] at hR
  change B+K/L-1≤(4*L^2)⁻¹ at hR
  have hK : 0≤K/L := div_nonneg w_square_integral_bound.1 hL.le
  have hK' : K/L≤1 := (div_le_one hL).2 (w_square_integral_bound.2.trans h₁)
  have hcoeff : |K/L-2|≤2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hm' : (m-1)*(K/L-2) ≤ (t^2/400)*2 := (le_abs_self _).trans (by
    rw [abs_mul];exact mul_le_mul hi hcoeff (abs_nonneg _) (by positivity))
  rw [count_density_moments hX hs hm hc h₁]
  change A/L^2 + m*K/L-2*m+1 ≤ (4*L^2)⁻¹+t^2/100
  rw [mul_div_assoc];nlinarith

theorem finite_density_variance {t : ℝ} (ht : 0<t) (hu : t≤1/16) :
    ∃ F : SchwartzMap (Coordinates 2) ℂ, StrictTest F ∧
      ∀ (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω→Config), Measurable X → Stationary P X → LocalMoment P X 2 →
      UnitCellL4 P X → |(processIntensity P X).toReal-1|≤t^2/400 →
      factorialTestDiscrepancy P X F ≤ ((Lscale t)^2*t^2/200)/3 →
      (∫ z,(windowCount (X z) (Lscale t)-1)^2 ∂P) ≤ (4*(Lscale t)^2)⁻¹ + t^2/100 := by
  let L := Lscale t
  let g := densityPair L
  have hL : 0<L := by dsimp [L,Lscale];positivity
  have h₁ : 1≤L := ((one_le_div₀ ht).2 (by linarith : t≤10^4)).trans (Lscale_lower ht (by linarith))
  obtain ⟨F,hF,H⟩ := finite_pair_transfer (Ω:=Ω) ht (by positivity : 0<L^2*t^2/200) (density_pair_meas L)
    (by norm_num : 0≤(1:ℝ)) (fun x=>by simpa only [one_mul] using! density_pair_bound L x) (fun _=>strict_density_pair ht hu)
  refine ⟨F,hF,?_⟩
  intro P _ X hX hs hm hc hi htest
  have h := H P X hX hc htest
  exact density_variance_from_integral ht hu hX hs hm hc hi h

theorem density_variance_of_matches {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω→Config} (hX : Measurable X)
    (hs : Stationary P X) (hm : LocalMoment P X 2) (hc : UnitCellL4 P X) (hi : UnitIntensity P X)
    (h₂ : Matches P X 2) {t : ℝ} (ht : 0<t) (hu : t≤1/16) :
    (∫ z,(windowCount (X z) (Lscale t)-1)^2 ∂P) ≤ (4*(Lscale t)^2)⁻¹ + t^2/100 := by
  obtain ⟨F,hF,H⟩ := finite_density_variance (Ω:=Ω) ht hu
  apply H P X hX hs hm hc
  · rw [processIntensity_eq_one hX hi];simp;positivity
  · unfold factorialTestDiscrepancy;rw [h₂ _ hF,sub_self,norm_zero];unfold Lscale;positivity

#print axioms finite_density_variance
#print axioms density_variance_of_matches
end Work2.W8
