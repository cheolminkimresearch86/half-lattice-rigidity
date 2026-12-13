module

public import Work2.Occurrences
public import Work2.Suspension
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

/-! Periodization of a finite family of occurrences with arbitrary multiplicities.
The normalized phase ranges over (0,1], giving physical period V. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Work2.Periodization
open Model

variable {N : ℕ}

def pos (V : ℝ) (y : Fin N → ℝ) (z : ℝ) (l : Fin N × ℤ) : ℝ :=
  V * (z + (l.2 : ℝ)) + y l.1

theorem locallyFinite (V : ℝ) (hV : 0 < V) (y : Fin N → ℝ) (z : ℝ) :
    Config.LocallyFiniteLabels (pos V y z) := by
  intro a b
  let T (i : Fin N) := Icc (⌊(a-y i)/V-z⌋ : ℤ) ⌈(b-y i)/V-z⌉
  apply (Set.finite_iUnion (fun i : Fin N => (Set.finite_Icc _ _).image
    (fun k : ℤ => (i,k)) : ∀ i, ((fun k : ℤ => (i,k)) '' T i).Finite)).subset
  rintro ⟨i,k⟩ ⟨ha,hb⟩
  change a ≤ V * (z + (k : ℝ)) + y i at ha
  change V * (z + (k : ℝ)) + y i ≤ b at hb
  apply mem_iUnion.mpr
  refine ⟨i, k, ⟨?_, ?_⟩, rfl⟩
  · apply Int.floor_le_iff.mpr
    have : (a-y i)/V ≤ z+(k:ℝ) := (div_le_iff₀ hV).2 (by linarith)
    linarith
  · apply Int.le_ceil_iff.mpr
    have : z+(k:ℝ) ≤ (b-y i)/V := (le_div_iff₀ hV).2 (by linarith)
    linarith

def config (V : ℝ) (hV : 0 < V) (y : Fin N → ℝ) (z : ℝ) : Config :=
  Config.ofLabels _ (locallyFinite V hV y z)

theorem count (V : ℝ) (hV : 0 < V) (y : Fin N → ℝ) (z : ℝ) (s : Set ℝ) :
    (config V hV y z).count s =
      ∑' l : Fin N × ℤ, s.indicator (fun _ => (1 : ℝ≥0∞)) (pos V y z l) :=
  Config.count_ofLabels _ _ _

theorem factorial (V : ℝ) (hV : 0 < V) (y : Fin N → ℝ) (z : ℝ)
    {n : ℕ} (F : Coordinates n → ℂ) :
    (config V hV y z).factorialSum F =
      ∑' l : Fin n ↪ (Fin N × ℤ), F (fun i => pos V y z (l i)) :=
  Config.factorialSum_ofLabels _ _ _

theorem measurable_config (V : ℝ) (hV : 0 < V) (y : Fin N → ℝ) :
    Measurable (config V hV y) := by
  apply (Config.measurable_iff_countingMeasure _).mpr
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [Config.countingMeasure_apply _ hs, count]
  exact Measurable.tsum (fun l => (measurable_const.indicator hs).comp
    (show Measurable (fun z => pos V y z l) by unfold pos; fun_prop))

theorem translate (V : ℝ) (hV : 0 < V) (y : Fin N → ℝ) (z t : ℝ) :
    (config V hV y z).translate t = config V hV y (z + t/V) := by
  apply Config.countingMeasure_injective
  ext s hs
  rw [Config.countingMeasure_apply _ hs, Config.countingMeasure_apply _ hs,
    Config.count_translate, count, count]
  apply tsum_congr
  intro l
  have he : pos V y z l + t = pos V y (z+t/V) l := by
    unfold pos
    field_simp
    ring
  classical
  simp [Set.indicator, he]

theorem periodic (V : ℝ) (hV : 0 < V) (y : Fin N → ℝ) :
    Function.Periodic (config V hV y) 1 := by
  intro z
  apply Config.countingMeasure_injective
  ext s hs
  rw [Config.countingMeasure_apply _ hs, Config.countingMeasure_apply _ hs, count, count]
  let e := Equiv.prodCongr (Equiv.refl (Fin N)) (Equiv.addRight (1 : ℤ))
  rw [← e.tsum_eq (fun l => s.indicator (fun _ => (1 : ℝ≥0∞)) (pos V y z l))]
  apply tsum_congr
  rintro ⟨i,k⟩
  apply congrArg
  change V*(z+1+(k:ℝ))+y i = V*(z+((k+1:ℤ):ℝ))+y i
  push_cast
  ring

private theorem periodic_unit_lintegral {f : ℝ → ENNReal} (hf : Function.Periodic f 1)
    (hfm : Measurable f) (a : ℝ) :
    ∫⁻ z, f (z+a) ∂Suspension.phaseLaw = ∫⁻ z, f z ∂Suspension.phaseLaw := by
  letI : VAddInvariantMeasure (AddSubgroup.zmultiples (1:ℝ)) ℝ volume :=
    ⟨fun c s _ => measure_preimage_add _ _ _⟩
  let mp := measurePreserving_add_right (volume : Measure ℝ) a
  have h := mp.setLIntegral_comp_preimage measurableSet_Ioc (s := Ioc a (a+1)) hfm
  have he : (fun z : ℝ => z+a) ⁻¹' Ioc a (a+1) = Ioc 0 1 := by
    ext z
    simp only [mem_preimage, mem_Ioc]
    constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith
  change ∫⁻ z in Ioc 0 1, f (z+a) = ∫⁻ z in Ioc 0 1, f z
  nth_rw 1 [← he]
  rw [h]
  simpa only [zero_add] using (isAddFundamentalDomain_Ioc (T:=1) (by norm_num) a volume).setLIntegral_eq
    (isAddFundamentalDomain_Ioc (T:=1) (by norm_num) 0 volume) f hf.map_vadd_zmultiples

theorem stationary (V : ℝ) (hV : 0 < V) (y : Fin N → ℝ) :
    Stationary Suspension.phaseLaw (config V hV y) := by
  intro t
  ext A hA
  have hm := measurable_config V hV y
  have hmt : Measurable (fun z => (config V hV y z).translate t) := (Config.measurable_translate t).comp hm
  rw [Measure.map_apply hmt hA, Measure.map_apply hm hA]
  let f := (config V hV y ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator (hm hA)
  have hp : Function.Periodic f 1 := by
    intro z
    classical
    change (if config V hV y (z+1) ∈ A then 1 else 0) = (if config V hV y z ∈ A then 1 else 0)
    rw [periodic V hV y z]
  have h := periodic_unit_lintegral hp hf (t/V)
  have he : (fun z => f (z+t/V)) = ((fun z => (config V hV y z).translate t) ⁻¹' A).indicator
      (fun _ => (1 : ℝ≥0∞)) := by
    funext z
    classical
    change (if config V hV y (z+t/V) ∈ A then 1 else 0) = (if (config V hV y z).translate t ∈ A then 1 else 0)
    rw [translate]
  rw [he, lintegral_indicator (hA.preimage hmt),
    setLIntegral_const] at h
  simpa [f, lintegral_indicator (hA.preimage hm), setLIntegral_const] using h

end Work2.Periodization
