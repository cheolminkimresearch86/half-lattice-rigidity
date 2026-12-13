module

public import Work2.SincCubature
public import Work2.Bump

@[expose] public section

/-! The actual integral in Lemma 1 vanishes. Poisson cubature on the half grid
and continuity under a strict contraction replace the individual Plancherel calculations. -/

open MeasureTheory Set Filter SchwartzMap
open scoped Topology

namespace Work2

noncomputable def cutoffPlane (z : ℝ × ℝ) : ℝ := (bandCutoff z.1).re * (bandCutoff z.2).re

private lemma cutoffPlane_cont : Continuous cutoffPlane :=
  ((Complex.continuous_re.comp bandCutoff.continuous).comp continuous_fst).mul
    ((Complex.continuous_re.comp bandCutoff.continuous).comp continuous_snd)

private lemma cutoffPlane_bd (z : ℝ × ℝ) : |cutoffPlane z| ≤ 1 := by
  rw [cutoffPlane,abs_mul]
  apply mul_le_one₀ _ (abs_nonneg _)
  · exact (Complex.abs_re_le_norm _).trans (bandCutoff_norm_le_one _)
  · exact (Complex.abs_re_le_norm _).trans (bandCutoff_norm_le_one _)

private theorem regular_reference_exact {r ε : ℝ} (hr : 0 ≤ r) (he : 0 < ε)
    (hm : ε+r < 1) :
    GridExact (fun z : ℝ × ℝ => cutoffTriple r ε cutoffPlane z * referenceThree z) := by
  let φ := fun x : ℝ => (bandCutoff (ε*x)).re
  let f := dilateSchwartz bandCutoff ε he
  have hh (x : ℝ) : f x = (φ x : ℂ) := by
    dsimp only [f,φ]
    rw [dilateSchwartz_apply]
    exact (Complex.conj_eq_iff_re.mp (bandCutoff_real _)).symm
  have hc : Continuous φ := Complex.continuous_re.comp (bandCutoff.continuous.comp (continuous_const.mul continuous_id))
  let L : PlaneFactors := [(r,0),(0,r),(r,-r)]
  let G := fun (A : PlaneFactors) (z : ℝ × ℝ) => φ z.1 * φ z.2 * planeProduct (L++A) z
  have H (A : PlaneFactors) (hx : ε+planeWidthX (L++A) < 2) (hy : ε+planeWidthY (L++A)<2) :
      GridExact (G A) := plane_sampling f hc hh (dilateSchwartz_support _ _ he bandCutoff_support) _ hx hy
  let A : PlaneFactors := [(1,0),(1,0)]
  let B : PlaneFactors := [(0,1),(0,1)]
  let C : PlaneFactors := [(1,-1),(1,-1)]
  let D : PlaneFactors := [(1,0),(0,1),(1,-1)]
  have H₀ := H [] (by simp [L,planeWidthX,abs_of_nonneg hr]; linarith)
    (by simp [L,planeWidthY,abs_of_nonneg hr]; linarith)
  have HA := H A (by simp [A,L,planeWidthX,abs_of_nonneg hr]; linarith)
    (by simp [A,L,planeWidthY,abs_of_nonneg hr]; linarith)
  have HB := H B (by simp [B,L,planeWidthX,abs_of_nonneg hr]; linarith)
    (by simp [B,L,planeWidthY,abs_of_nonneg hr]; linarith)
  have HC := H C (by simp [C,L,planeWidthX,abs_of_nonneg hr]; linarith)
    (by simp [C,L,planeWidthY,abs_of_nonneg hr]; linarith)
  have HD := H D (by simp [D,L,planeWidthX,abs_of_nonneg hr]; linarith)
    (by simp [D,L,planeWidthY,abs_of_nonneg hr]; linarith)
  convert (((H₀.sub HA).sub HB).sub HC).add (HD.const_mul 2) using 1
  funext ⟨x,y⟩
  have hxy : r*x+-r*y = r*(x-y) := by ring
  simp [G,L,A,B,C,D,planeProduct,referenceThree_eq,cutoffTriple,realTriple,
    cutoffPlane,φ,hxy,sub_eq_add_neg]
  ring

theorem continuous_sine_triple_integral_zero :
    (∫ z : ℝ × ℝ, realTriple 1 z * Model.sineDensity ![0,z.1,z.2]) = 0 := by
  let d := fun n : ℕ => 1 / ((n:ℝ)+2)
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hsmall (n : ℕ) : d n ≤ 1/2 := by
    dsimp [d]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hd0 : Tendsto d atTop (𝓝 0) := by
    simpa [d,one_div, Pi.inv_apply] using! (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  let r := fun n : ℕ => 1 - d n
  let ε := fun n : ℕ => d n / 2
  apply reference_integral_zero_of_cutoff_quadrature
    (r:=r) (ε:=ε) (χ:=cutoffPlane) (B:=1)
    (by simpa [r] using (tendsto_const_nhds (x:=(1:ℝ))).sub hd0)
    (fun n => by dsimp [r]; linarith [hsmall n])
    (by simpa [ε] using hd0.div_const 2)
    cutoffPlane_cont (by simp [cutoffPlane,bandCutoff_zero]) cutoffPlane_bd
  intro n
  have h := (regular_reference_exact (r:=r n) (ε:=ε n)
    (by dsimp [r]; linarith [hsmall n])
    (by dsimp [ε]; exact div_pos (hd n) (by norm_num))
    (by dsimp [r,ε]; linarith [hd n])).value
  rw [h, ← tsum_mul_left]
  exact tsum_congr fun j => by ring

#print axioms Work2.continuous_sine_triple_integral_zero

end Work2
