module

public import Work2.W8RobustGridTail
public import Work2.W8CellBounds
public import Work2.W8AnchorSymmetry
public import Work2.W8RobustWindow

@[expose] public section

/-! Reduced triple estimates for the far and snapped regions, with actual
cell masses under the uniform fourth moment bound. -/
noncomputable section
open MeasureTheory Set Classical
open scoped ENNReal
namespace Work2.W8
open Model

def gapCell (p : ℤ×ℤ) : Set (Coordinates 2) := {z | z 0 ∈ Ico (p.1:ℝ) (p.1+1) ∧ z 1 ∈ Ico (p.2:ℝ) (p.2+1)}
theorem gapCell_meas (p : ℤ×ℤ) : MeasurableSet (gapCell p) :=
  ((measurable_pi_apply 0) measurableSet_Ico).inter ((measurable_pi_apply 1) measurableSet_Ico)

theorem lintegral_grid_cover (μ : Measure (Coordinates 2)) (f : Coordinates 2→ℝ≥0∞) (W : ℤ×ℤ→ℝ≥0∞)
    (h : ∀ p, ∀ z ∈ gapCell p, f z≤W p) :
    (∫⁻ z, f z ∂μ) ≤ ∑' p, W p*μ (gapCell p) := by
  let F p := (gapCell p).indicator (fun _ => W p)
  have mm (p) : Measurable (F p) := measurable_const.indicator (gapCell_meas p)
  calc
    _ ≤ ∫⁻ z, ∑' p, F p z ∂μ := lintegral_mono fun z => by
      let p : ℤ×ℤ := (⌊z 0⌋,⌊z 1⌋)
      have hz : z ∈ gapCell p := ⟨⟨Int.floor_le _,Int.lt_floor_add_one _⟩,⟨Int.floor_le _,Int.lt_floor_add_one _⟩⟩
      exact (h p z hz).trans ((show W p = F p z from by simp [F,hz]).trans_le (le_tsum (fun q => F q z) p))
    _ = _ := by
      rw [lintegral_tsum (fun i => (mm i).aemeasurable)]
      apply tsum_congr
      intro p
      rw [show (∫⁻ z, F p z ∂μ) = ∫⁻ _ in gapCell p,W p ∂μ from lintegral_indicator (gapCell_meas p) _,setLIntegral_const]

def symmetricRegion (M : ℝ) : Set (Coordinates 2) :=
  {z | |z 0|≤M ∧ |z 1|≤M ∧ |z 0-z 1|≤M}

def negativeTriple (z : Coordinates 2) := ENNReal.ofReal (-(tripleS (z 0) (z 1)))

theorem gridTriple_nonneg (p : ℤ×ℤ) : 0≤gridTriple p :=
  mul_nonneg (mul_nonneg (gridWeight_pos _).le (gridWeight_pos _).le) (gridWeight_pos _).le

private theorem outside_large {M : ℝ} (hm : 12≤M) {p : ℤ×ℤ} {z : Coordinates 2}
    (hc : z ∈ gapCell p) (hz : z ∉ symmetricRegion M) : ⌈M/4⌉₊ ≤ max p.1.natAbs p.2.natAbs := by
  apply Nat.ceil_le.mpr
  by_contra! hh
  have hi : (p.1.natAbs:ℝ)≤(max p.1.natAbs p.2.natAbs:ℕ) := by exact_mod_cast le_max_left _ _
  have hj : (p.2.natAbs:ℝ)≤(max p.1.natAbs p.2.natAbs:ℕ) := by exact_mod_cast le_max_right _ _
  have e (a : ℤ) : (a.natAbs:ℝ) = |(a:ℝ)| := by rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [e] at hi hj
  have h (i : ℤ) (u : ℝ) (hu : u ∈ Ico (i:ℝ) (i+1)) : |u| ≤ |(i:ℝ)|+1 := by
    exact abs_le.mpr ⟨by linarith [neg_abs_le (i:ℝ),hu.1],by linarith [le_abs_self (i:ℝ),hu.2]⟩
  have hu := h p.1 (z 0) hc.1
  have hv := h p.2 (z 1) hc.2
  apply hz
  exact ⟨by linarith,by linarith,by linarith [abs_sub (z 0) (z 1)]⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω→Config}

theorem far_negative_mass (hX : Measurable X) (hcell : UnitCellL4 P X) {M : ℝ} (hM : 12≤M) :
    (∫⁻ z in (symmetricRegion M)ᶜ, negativeTriple z ∂factorialReduced P X 2) ≤
      ENNReal.ofReal (1350000*(2+Real.log M)/M) := by
  let μ := factorialReduced P X 2
  let K := (symmetricRegion M)ᶜ
  let W (p : ℤ×ℤ) := if ⌈M/4⌉₊≤max p.1.natAbs p.2.natAbs then ENNReal.ofReal (gridTriple p) else 0
  have mK : MeasurableSet K := by
    have mh : MeasurableSet (symmetricRegion M) := by
      unfold symmetricRegion
      have c0 : Continuous (fun z : Coordinates 2 => |z 0|) := by fun_prop
      have c1 : Continuous (fun z : Coordinates 2 => |z 1|) := by fun_prop
      have c2 : Continuous (fun z : Coordinates 2 => |z 0-z 1|) := by fun_prop
      exact (measurableSet_le c0.measurable measurable_const).inter ((measurableSet_le c1.measurable measurable_const).inter (measurableSet_le c2.measurable measurable_const))
    exact mh.compl
  rw [←lintegral_indicator mK]
  apply (lintegral_grid_cover μ _ (fun p => 27*W p) ?_).trans
  · calc
      _ ≤ ∑' p, (27*W p)*500 := ENNReal.tsum_le_tsum fun p => mul_le_mul_right (triple_cell_mass hX hcell p.1 p.2) _
      _ = (27*500)*(∑' p,W p) := by rw [←ENNReal.tsum_mul_left]; apply tsum_congr; intro p; ring
      _ ≤ (27*500)*ENNReal.ofReal (100*(2+Real.log M)/M) := mul_le_mul_right (gridTriple_log_tail hM) _
      _ = _ := by
        rw [show (27*500:ℝ≥0∞)=ENNReal.ofReal (27*500) by norm_num,←ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring
  · intro p z hc
    by_cases he : z∈K
    · rw [indicator_of_mem he]
      dsimp only [W]
      rw [if_pos (outside_large hM hc he),show (27:ℝ≥0∞)=ENNReal.ofReal 27 by norm_num,←ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      exact (neg_le_abs _).trans ((triple_cell_envelope p.1 p.2 hc.1 hc.2).trans_eq (by unfold gridTriple; ring))
    · rw [indicator_of_notMem he]; exact zero_le

theorem good_negative_mass (hX : Measurable X) (hcell : UnitCellL4 P X) {δ : ℝ} (hδ : 0≤δ) (hd : δ≤1/16) :
    (∫⁻ z in {z : Coordinates 2 | closeHalf δ (z 0) ∧ closeHalf δ (z 1)},
      negativeTriple z ∂factorialReduced P X 2) ≤ ENNReal.ofReal (2700000*δ) := by
  let μ := factorialReduced P X 2
  let K := {z : Coordinates 2 | closeHalf δ (z 0) ∧ closeHalf δ (z 1)}
  have mz (i : Fin 2) : Measurable (fun z : Coordinates 2 => z i) := measurable_pi_apply i
  have mk : MeasurableSet K := (mz 0 (measurable_closeHalf δ)).inter (mz 1 (measurable_closeHalf δ))
  rw [←lintegral_indicator mk]
  apply (lintegral_grid_cover μ _ (fun p => ENNReal.ofReal (180*δ)*ENNReal.ofReal (gridTriple p)) ?_).trans
  · calc
      _ ≤ ∑' p, (ENNReal.ofReal (180*δ)*ENNReal.ofReal (gridTriple p))*500 :=
        ENNReal.tsum_le_tsum fun p => mul_le_mul_right (triple_cell_mass hX hcell p.1 p.2) _
      _ = (ENNReal.ofReal (180*δ)*500)*(∑' p,ENNReal.ofReal (gridTriple p)) := by rw [←ENNReal.tsum_mul_left]; apply tsum_congr; intro p; ring
      _ ≤ (ENNReal.ofReal (180*δ)*500)*24 := mul_le_mul_right gridTriple_total _
      _ ≤ _ := by
        rw [show (500:ℝ≥0∞)=ENNReal.ofReal 500 by norm_num, show (24:ℝ≥0∞)=ENNReal.ofReal 24 by norm_num,
          ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal; linarith
  · intro p z hc
    by_cases he : z∈K
    · rw [indicator_of_mem he]; rw [←ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      exact (le_max_left _ _).trans ((negative_good_triple p.1 p.2 hd hc.1 hc.2 he.1 he.2).trans_eq (by unfold gridTriple; ring))
    · rw [indicator_of_notMem he]; exact zero_le

#print axioms far_negative_mass
#print axioms good_negative_mass
end Work2.W8
