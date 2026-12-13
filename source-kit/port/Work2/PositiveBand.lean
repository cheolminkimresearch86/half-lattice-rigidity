module

public import Work2.SpectralSmooth
public import Work2.BandSynthesis
public import Work2.StrictRegion
public import Work2.Dilate
public import Work2.SquareTest
public import Work2.W8Taper
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! Compact positive frequency representations, products and Schwartz tapering.
The budget is an l1 norm on the frequency in the actual n coordinates. -/
noncomputable section
open MeasureTheory Set Filter SchwartzMap
open scoped FourierTransform
namespace Work2.Band
open Model

def HasBand {n : ℕ} (b : ℝ) (f : Coordinates n → ℂ) : Prop :=
  ∃ μ : Measure (Coordinates n), IsFiniteMeasure μ ∧
    (∀ᵐ u ∂μ, bandwidth u ≤ b) ∧ ∀ x, f x = ∫ u, coordinateWave u x ∂μ

theorem bandwidth_add {n : ℕ} (u v : Coordinates n) :
    bandwidth (u+v) ≤ bandwidth u+bandwidth v := by
  unfold bandwidth; rw [←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => abs_add_le _ _)

private theorem norm_le_band {n : ℕ} (u : Coordinates n) : ‖u‖≤bandwidth u := by
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _ => abs_nonneg (u i)))).2
  intro i
  exact Finset.single_le_sum (fun j _ => abs_nonneg (u j)) (Finset.mem_univ i)

private theorem add_wave {n : ℕ} (u v x : Coordinates n) :
    coordinateWave (u+v) x = coordinateWave u x * coordinateWave v x := by
  unfold coordinateWave;rw [←Complex.exp_add,←add_mul,←Complex.ofReal_add]
  simp only [Pi.add_apply,mul_add, Finset.sum_add_distrib]

theorem HasBand.mul {n : ℕ} {a b : ℝ} {f g : Coordinates n → ℂ}
    (hf : HasBand a f) (hg : HasBand b g) : HasBand (a+b) (fun x => f x*g x) := by
  obtain ⟨μ,hμ,hf₁,hf₂⟩ := hf
  obtain ⟨ν,hν,hg₁,hg₂⟩ := hg
  let h : Coordinates n × Coordinates n → Coordinates n := fun z => z.1+z.2
  have hm : Measurable h := measurable_fst.add measurable_snd
  refine ⟨(μ.prod ν).map h,inferInstance,?_,?_⟩
  · apply (ae_map_iff hm.aemeasurable (measurableSet_le (continuous_bandwidth n).measurable measurable_const)).2
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=ν)).ae hf₁,
      (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=ν)).ae hg₁] with z hz hz'
    exact (bandwidth_add z.1 z.2).trans (add_le_add hz hz')
  · intro x
    change f x*g x=_
    have hxc : Continuous (fun u : Coordinates n => coordinateWave u x) := by unfold coordinateWave; fun_prop
    rw [hf₂,hg₂,integral_map hm.aemeasurable hxc.aestronglyMeasurable]
    simpa only [h,add_wave] using (integral_prod_mul (μ:=μ) (ν:=ν)
      (fun u => coordinateWave u x) (fun v => coordinateWave v x)).symm

theorem taperSchwartz {n : ℕ} {a : ℝ} (ha : 0<a) :
    ∃ G : SchwartzMap (Coordinates n) ℂ, (∀ x, G x = ∏ i, (Cutoffs.chi (a*x i):ℂ)) ∧
    ∀ u ∈ tsupport (fourier G), bandwidth u ≤ n*a := by
  let f := dilateSchwartz Cutoffs.chiTest a ha
  have hb := dilateSchwartz_support Cutoffs.chiTest a ha Cutoffs.chiTest_band
  obtain ⟨G,hG,hS⟩ := exists_bandlimited_tensor (fun _ : Fin n => f)
    (fun _ => isCompact_Icc.of_isClosed_subset isClosed_closure hb)
  refine ⟨G,fun x => by simp [hG,f,Cutoffs.chiTest_apply],?_⟩
  intro u hu
  calc
    bandwidth u ≤ ∑ _ : Fin n, a := Finset.sum_le_sum (fun i _ => abs_le.mpr (hb (hS hu i trivial)))
    _ = _ := by simp

/-- A strict full-coordinate test for each compact spectral product below the band. -/
theorem strict_taper {n : ℕ} {a b : ℝ} {F : Coordinates n → ℂ}
    (h : HasBand b F) (ha : 0<a) (hm : b+n*a<2) :
    ∃ G : SchwartzMap (Coordinates n) ℂ, StrictTest G ∧
      ∀ x, G x=F x*∏ i, (Cutoffs.chi (a*x i):ℂ) := by
  obtain ⟨μ,hμ,hfreq,hF⟩ := h
  have ht : Function.HasTemperateGrowth F := by
    rw [funext hF]
    exact temperate_characteristic μ (hfreq.mono (fun u hu => (norm_le_band u).trans hu))
  obtain ⟨χ,hχ,hχb⟩ := taperSchwartz (n:=n) ha
  let G := (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) ht) χ
  have eqG (x) : G x = F x*χ x := mul_comm _ _
  refine ⟨G,?_,fun x => by rw [eqG,hχ]⟩
  have hs := tsupport_spectral_cutoff_subset μ (u:=id) measurable_id (a:=fun _ => (1:ℂ))
    measurable_const (integrable_const _) χ.continuous.measurable χ.integrable
    (K:={u : Coordinates n | bandwidth u ≤ b+n*a}) (isClosed_le (continuous_bandwidth n) continuous_const)
  simp only [one_mul,id_eq,←hF,←eqG] at hs
  have he := hs (hfreq.mono (fun u hu η hη => (bandwidth_add u η).trans (add_le_add hu (hχb η hη))))
  apply (strictTest_iff_margin G).mpr
  refine ⟨(isCompact_closedBall (0 : Coordinates n) 2).of_isClosed_subset (isClosed_tsupport _) ?_,
    b+n*a,hm,fun u hu => he hu⟩
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_band u).trans ((he hu).trans hm.le)
end Work2.Band
