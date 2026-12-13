module

public import Work2.W9SharpTransfer
public import Work2.W8NyquistMass
public import Work2.W10Arithmetic

@[expose] public section

/-! Uniform sharp-pair transfer with a logarithmic endpoint rate, for the
actual periodic zeta law at V. No continuity of gap test sets is required. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace Work2.Arithmetic
open Model W10

def periodicIntensity (V : ℝ) (s : Set ℝ) : ℝ :=
  if hV : 0<V then (factorialPairReduced Suspension.phaseLaw (periodicZeta V hV)).real s else 0

theorem defectSet_eq (M δ : ℝ) : W10.Ordinates.defectSet M δ = W8.defectSet M δ := by
  ext x
  change (|x|≤M ∧ δ≤halfDist x) ↔ ¬W8.closeHalf δ x ∧ x∈Icc (-M) M
  have hc : δ≤halfDist x ↔ ¬W8.closeHalf δ x := by rw [← not_lt,halfDist_lt];rfl
  rw [hc,abs_le]
  exact and_comm

theorem sharp_endpoint_with_constant (h : normalizedCounting) (C : ℝ) (hC : 0≤C)
    (hg : ∀ u : ℝ, (((ordinates h).signedClosed u (u+1)).card:ℝ) ≤ C*(1+Real.log (2+|u|)))
    (M : ℝ) (hM : 0≤M) : ∀ V : ℝ, 2*M<V → ∀ s : Set ℝ,
    MeasurableSet s → (∀ x∈s,|x|≤M) →
    |periodicIntensity V s - ((ordinates h).trueCount V M s:ℝ)/V| ≤
      (3*(8*C*(1+M)^2)^2)*(1+Real.log (2+V))^2/V := by
  let Y := ordinates h
  let B := 8*C*(1+M)^2
  have hB : 0≤B := by dsimp [B];positivity
  intro V hv s hs hgap
  have hV : 0<V := by linarith
  let L := 1+Real.log (2+V)
  have hL : 0≤L := by dsimp [L];linarith [Real.log_nonneg (by linarith : 1≤2+V)]
  have hc {a b : ℝ} (h1 : b-a≤M) (h2 : |a|≤V+M) : ((Y.signedClosed a b).card:ℝ)≤B*L :=
    Y.endpoint_cell_count C hC hg hV.le hM h1 h2
  have ha := hc (a:=V-M) (b:=V) (by linarith) (by rw [abs_of_nonneg (by linarith : 0≤V-M)];linarith)
  have hb := hc (a:=0) (b:=M) (by linarith) (by rw [abs_zero];linarith)
  have hd := hc (a:=V) (b:=V+M) (by linarith) (by rw [abs_of_pos hV];linarith)
  rw [periodicIntensity,dif_pos hV,periodic_reduced_eq h V M s hs hM hv hgap,←sub_div,abs_div,abs_of_pos hV]
  apply div_le_div_of_nonneg_right _ hV.le
  apply (Y.finite_endpoint M V s hM hv hgap).trans
  change _ ≤ 3*B^2*L^2
  calc
    _ ≤ (B*L)*(2*(B*L)+B*L) := by gcongr
    _ = _ := by ring

theorem sharp_endpoint_rate (h : normalizedCounting) (hg : (ordinates h).SignedCellGrowth)
    (M : ℝ) (hM : 0≤M) : ∃ K : ℝ, 0≤K ∧ ∀ V : ℝ, 2*M<V → ∀ s : Set ℝ,
    MeasurableSet s → (∀ x∈s,|x|≤M) →
    |periodicIntensity V s - ((ordinates h).trueCount V M s:ℝ)/V| ≤ K*(1+Real.log (2+V))^2/V := by
  obtain ⟨C,hC,hg⟩ := hg
  exact ⟨_,by positivity,sharp_endpoint_with_constant h C hC hg M hM⟩

private theorem shifted_log_square_rate :
    Tendsto (fun V : ℝ => (1+Real.log (2+V))^2/V) atTop (𝓝 0) := by
  have hinv := (tendsto_inv_atTop_zero : Tendsto (fun V : ℝ => V⁻¹) atTop (𝓝 0))
  have hshift : Tendsto (fun V : ℝ => 2+V) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
  have hl (k : ℕ) : Tendsto (fun V : ℝ => Real.log V^k/V) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero
  have h2 := (tendsto_const_nhds (x:=(1:ℝ))).add (hinv.const_mul 2)
  have hh := hinv.add ((((hl 1).comp hshift).const_mul 2).add ((hl 2).comp hshift) |>.mul h2)
  simp only [mul_zero,zero_add,zero_mul,add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with V hv
  change V⁻¹ + (2*(Real.log (2+V)^1/(2+V))+Real.log (2+V)^2/(2+V))*(1+2*V⁻¹) = _
  field_simp [(by linarith : 2+V≠0),hv.ne'] <;> ring

theorem reduced_sharp_difference (h : normalizedCounting) (hg : (ordinates h).SignedCellGrowth)
    (M : ℝ) (hM : 0≤M) (s : Set ℝ) (hs : MeasurableSet s) (hgap : ∀ x∈s,|x|≤M) :
    Tendsto (fun V => periodicIntensity V s-((ordinates h).trueCount V M s:ℝ)/V) atTop (𝓝 0) := by
  obtain ⟨K,hK,hb⟩ := sharp_endpoint_rate h hg M hM
  have hr := shifted_log_square_rate.const_mul K
  simp only [mul_zero] at hr
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) _ hr
  filter_upwards [eventually_gt_atTop (2*M)] with V hV
  simpa [Real.norm_eq_abs,mul_div_assoc] using hb V hV s hs hgap

theorem short_transfer (h : normalizedCounting) (hg : (ordinates h).SignedCellGrowth)
    (d : ℝ) (hd : 0≤d) :
    Tendsto (fun V => periodicIntensity V (Icc (-d) d) - (ordinates h).shortDensity d V) atTop (𝓝 0) := by
  simpa [Ordinates.shortDensity,Ordinates.shortCount_eq_true] using
    reduced_sharp_difference h hg d hd (Icc (-d) d) measurableSet_Icc (fun _ hx => abs_le.mpr hx)

theorem defect_transfer (h : normalizedCounting) (hg : (ordinates h).SignedCellGrowth)
    (M δ : ℝ) (hM : 0≤M) :
    Tendsto (fun V => periodicIntensity V (W8.defectSet M δ) - (ordinates h).defectDensity M δ V) atTop (𝓝 0) := by
  simpa [Ordinates.defectDensity,Ordinates.defectCount_eq_true,defectSet_eq] using
    reduced_sharp_difference h hg M hM (W8.defectSet M δ) (W8.measurable_defectSet M δ)
      (fun _ hx => abs_le.mpr hx.2)

/-- The arithmetic implication with exactly the margin used in Appendix B.2. -/
theorem stability_from_periodic_bound (h : normalizedCounting) (hg : (ordinates h).SignedCellGrowth)
    (d M δ ε η : ℝ) (hd : 0≤d) (hM : 0≤M) (hε : 0<ε) (hη : 0<η)
    (hp : ∀ᶠ V : ℝ in atTop, periodicIntensity V (W8.defectSet M δ) ≤ 2*η →
      periodicIntensity V (Icc (-d) d) ≤ ε/2) :
    ∀ᶠ V : ℝ in atTop, ε≤(ordinates h).shortDensity d V → η≤(ordinates h).defectDensity M δ V := by
  have hA := (short_transfer h hg d hd).eventually_const_lt (show -ε/4<0 by linarith)
  have hD := (defect_transfer h hg M δ hM).eventually_lt_const hη
  filter_upwards [hp,hA,hD] with V hV ha hh
  intro hbig
  by_contra! hn
  have hi := hV (by linarith)
  linarith

#print axioms sharp_endpoint_rate
#print axioms stability_from_periodic_bound
end Work2.Arithmetic
