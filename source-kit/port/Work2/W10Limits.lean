module

public import Work2.W10Gaps
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! Asymptotic form of the ordered consecutive-gap estimate. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Work2.W10.Ordinates

def gapDensity (Y : Ordinates) (δ V : ℝ) : ℝ := (Y.badGaps δ V).card / V
def defectDensity (Y : Ordinates) (M δ V : ℝ) : ℝ := Y.defectCount M δ V / V
def shortDensity (Y : Ordinates) (d V : ℝ) : ℝ := Y.shortCount d V / V

theorem defect_density_bound (Y : Ordinates) (M δ V : ℝ) (hM : 0 ≤ M) (hδ : 0<δ)
    (hV : 0<V) (K : ℕ) (hK : 0<K) :
    Y.defectDensity M δ V ≤ ((Y.pairMoment M V : ℝ)/V)/K +
      (K:ℝ)*(K+1)*(Y.badGaps (δ/K) (V+M)).card/V := by
  have hx := Y.defect_count_bound (V:=V) hM hδ K
  have hh : (K:ℝ)*(Y.defectCount M δ V:ℝ) ≤ (Y.pairMoment M V : ℝ) +
      K*(K*(K+1))*(Y.badGaps (δ/K) (V+M)).card := by exact_mod_cast hx
  unfold defectDensity
  have hk : 0<(K:ℝ) := by exact_mod_cast hK
  calc
    _ ≤ ((Y.pairMoment M V:ℝ) + K*(K*(K+1))*(Y.badGaps (δ/K) (V+M)).card) / K / V := by
      apply div_le_div_of_nonneg_right _ hV.le
      apply (le_div_iff₀ hk).mpr
      simpa only [mul_comm (Y.defectCount M δ V:ℝ)] using hh
    _ = _ := by field_simp

theorem gapDensity_shift (Y : Ordinates) {τ : ℝ}
    (h : Tendsto (Y.gapDensity τ) atTop (𝓝 0)) (M : ℝ) :
    Tendsto (fun V : ℝ => (Y.badGaps τ (V+M)).card / V) atTop (𝓝 0) := by
  have h1 := h.comp (tendsto_atTop_add_const_right atTop M tendsto_id)
  have h2 : Tendsto (fun V : ℝ => 1 + M/V) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=(1:ℝ))).add
      (tendsto_inv_atTop_zero.const_mul M)
  have hh := h1.mul h2
  simp only [zero_mul] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (max 0 (-M))] with V hV
  have hv : V ≠ 0 := (lt_of_le_of_lt (le_max_left _ _) hV).ne'
  have hm : V+M ≠ 0 := by linarith [lt_of_le_of_lt (le_max_right 0 (-M)) hV]
  change (Y.badGaps τ (V+M)).card / (V+M) * (1+M/V) = _
  field_simp

/-- Vanishing gap defect density forces vanishing pair defect density
from the local neighbor-square estimate. -/
theorem defect_tendsto_of_gaps (Y : Ordinates) (M δ : ℝ) (hM : 0 ≤ M) (hd : 0<δ)
    (hC : ∃ C : ℝ, ∀ᶠ V : ℝ in atTop, (Y.pairMoment M V : ℝ)/V ≤ C)
    (hg : ∀ τ : ℝ, 0<τ → Tendsto (Y.gapDensity τ) atTop (𝓝 0)) :
    Tendsto (Y.defectDensity M δ) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hC
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt (max 0 (2*C/ε))
  have hk : 0 < (K:ℝ) := (le_max_left _ _).trans_lt hK
  have hk' : 0 < K := by exact_mod_cast hk
  have hsmall : C/(K:ℝ) < ε/2 := by
    have hz := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hK)
    apply (div_lt_iff₀ hk).mpr
    linarith
  have ht := (Y.gapDensity_shift (hg (δ/K) (div_pos hd hk)) M).const_mul ((K:ℝ)*(K+1))
  have ht' : ∀ᶠ V : ℝ in atTop, ((K:ℝ)*(K+1))*((Y.badGaps (δ/K) (V+M)).card/V) < ε/2 := by
    apply ht.eventually_lt_const
    simpa using half_pos hε
  filter_upwards [hC,ht',eventually_gt_atTop (0:ℝ)] with V hv ht hv₀
  have hh := Y.defect_density_bound M δ V hM hd hv₀ K hk'
  have hz := (div_le_div_of_nonneg_right hv hk.le).trans_lt hsmall
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ Y.defectDensity M δ V from div_nonneg (Nat.cast_nonneg _) hv₀.le)]
  linarith [show (K:ℝ)*(K+1)*((Y.badGaps (δ/K) (V+M)).card/V) =
    (K:ℝ)*(K+1)*(Y.badGaps (δ/K) (V+M)).card/V by ring]

/-- This consumes the qualitative implication from arithmetic Corollary 1.
No convergence rate of the density-one gap assumption occurs in the result. -/
theorem short_tendsto_of_stability (Y : Ordinates) (d : ℝ)
    (hstab : ∀ ε : ℝ, 0<ε → ∃ M δ η : ℝ, 0≤M ∧ 0<δ ∧ 0<η ∧
      ∀ᶠ V : ℝ in atTop, ε≤Y.shortDensity d V → η≤Y.defectDensity M δ V)
    (hC : ∀ M : ℝ, 0≤M → ∃ C : ℝ, ∀ᶠ V : ℝ in atTop, (Y.pairMoment M V : ℝ)/V ≤ C)
    (hg : ∀ τ : ℝ, 0<τ → Tendsto (Y.gapDensity τ) atTop (𝓝 0)) :
    Tendsto (Y.shortDensity d) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M,δ,η,hM,hd,hη,h⟩ := hstab ε hε
  have ht := (Y.defect_tendsto_of_gaps M δ hM hd (hC M hM) hg).eventually_lt_const hη
  filter_upwards [h,ht,eventually_gt_atTop (0:ℝ)] with V h₁ h₂ h₃
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ Y.shortDensity d V from div_nonneg (Nat.cast_nonneg _) h₃.le)]
  exact lt_of_not_ge (fun e => (not_le_of_gt h₂) (h₁ e))

#print axioms defect_density_bound
#print axioms defect_tendsto_of_gaps
#print axioms short_tendsto_of_stability
end Work2.W10.Ordinates
