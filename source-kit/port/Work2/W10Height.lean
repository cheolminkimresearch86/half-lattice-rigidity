module

public import Work2.ArithmeticCountBase
public import Work2.W10Limits
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-! Actual height unfolding, multiplicity-counted simplicity and ordered physical
short-pair counts. None of the definitions identify labels at a repeated zero. -/
noncomputable section
open Filter Finset Set
open scoped Topology
namespace Work2.W10

theorem phi_dist {x y T : ℝ} (hx : x ∈ Set.Icc 1 T) (hy : y ∈ Set.Icc 1 T) :
    |phi y - phi x| ≤ ((Real.log T+1)/(2*Real.pi))*|y-x| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜:=ℝ) (f:=phi)
    (s:=Set.Icc 1 T) (C:=(Real.log T+1)/(2*Real.pi))
    (fun z hz => (phi_deriv (by linarith [hz.1])).differentiableAt) (by
      intro z hz
      have hz' : 0<z := by linarith [hz.1]
      have := Real.log_nonneg hz.1
      rw [(phi_deriv hz').deriv,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right (add_le_add_left (Real.log_le_log hz' hz.2) _) (by positivity))
    (convex_Icc _ _) hx hy
  simpa [Real.norm_eq_abs] using h

namespace Ordinates

def nonsimple (Y : Ordinates) (V : ℝ) : Finset ℕ :=
  (Y.prefixSites V).filter (fun i => (Y.neighbors 0 i).Nonempty)

def simple (Y : Ordinates) (V : ℝ) : Finset ℕ :=
  (Y.prefixSites V).filter (fun i => ¬(Y.neighbors 0 i).Nonempty)

theorem nonsimple_le_short (Y : Ordinates) (V d : ℝ) (hd : 0≤d) :
    (Y.nonsimple V).card ≤ Y.shortCount d V := by
  classical
  unfold nonsimple shortCount
  have h := (Finset.sum_boole (R:=ℕ) (fun i => (Y.neighbors 0 i).Nonempty) (Y.prefixSites V))
  simp only [Nat.cast_id] at h
  rw [← h]
  apply Finset.sum_le_sum
  intro i hi
  split_ifs with h
  · obtain ⟨j,hj⟩ := h
    obtain ⟨h₁,h₂⟩ := (Y.mem_neighbors _ _ _).mp hj
    exact Finset.card_pos.mpr ⟨j,(Y.mem_neighbors _ _ _).mpr ⟨h₁,h₂.trans hd⟩⟩
  · exact Nat.zero_le _

/-- Multiplicity-counted simple occurrences have limiting fraction one. -/
theorem simplicity_of_short (Y : Ordinates) (d : ℝ) (hd : 0≤d)
    (hshort : Tendsto (Y.shortDensity d) atTop (𝓝 0))
    (hN : Tendsto (fun V : ℝ => ((Y.prefixSites V).card:ℝ)/V) atTop (𝓝 1)) :
    Tendsto (fun V : ℝ => ((Y.simple V).card:ℝ)/(Y.prefixSites V).card) atTop (𝓝 1) := by
  have hn : Tendsto (fun V : ℝ => ((Y.nonsimple V).card:ℝ)/V) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hshort
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with V hv using (div_nonneg (Nat.cast_nonneg _) hv.le)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with V hv
      exact div_le_div_of_nonneg_right (by exact_mod_cast Y.nonsimple_le_short V d hd) hv.le
  have ht := hN.sub hn
  have ht' := ht.div hN (by norm_num)
  simp only [sub_zero,div_self one_ne_zero] at ht'
  apply ht'.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with V hv
  have hs : ((Y.nonsimple V).card:ℝ) + (Y.simple V).card = (Y.prefixSites V).card := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s:=Y.prefixSites V) (fun i => (Y.neighbors 0 i).Nonempty))
  change (_ / V - _ / V) / (_ / V) = _
  rw [← sub_div,div_div_div_cancel_right₀ hv.ne']
  congr 1
  linarith

/-- The finite BGST height window, open at the lower endpoint. -/
def heightWindow (Y : Ordinates) (γ : ℕ → ℝ) (a T : ℝ) :=
  (Y.prefixSites (phi T)).filter (fun i => a < γ i ∧ γ i ≤ T)

/-- Ordered distinct-label pairs with both ordinates in the physical window. -/
def heightShort (Y : Ordinates) (γ : ℕ → ℝ) (a T ell : ℝ) : ℕ :=
  ∑ i ∈ Y.heightWindow γ a T, ((Y.heightWindow γ a T).filter
    (fun j => i≠j ∧ |γ j-γ i| *Real.log T/(2*Real.pi)≤ell)).card

theorem heightShort_le (Y : Ordinates) (γ : ℕ → ℝ) (hγ : ∀ i, 1≤γ i)
    (hu : ∀ i, Y.y i=phi (γ i)) {a T ell d : ℝ} (hT : 1<T)
    (hcut : (1+(Real.log T)⁻¹)*ell ≤ d) :
    Y.heightShort γ a T ell ≤ Y.shortCount d (phi T) := by
  classical
  unfold heightShort shortCount
  apply (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  intro i hi
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hj,hij,hb⟩ := Finset.mem_filter.mp hj
  have hiT := (Finset.mem_filter.mp hi).2.2
  have hjT := (Finset.mem_filter.mp hj).2.2
  apply (Y.mem_neighbors _ _ _).mpr
  refine ⟨hij,?_⟩
  rw [hu,hu]
  have hl := Real.log_pos hT
  calc
    _ ≤ _ := phi_dist ⟨hγ i,hiT⟩ ⟨hγ j,hjT⟩
    _ = (1+(Real.log T)⁻¹)*(|γ j-γ i| *Real.log T/(2*Real.pi)) := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left hb (by positivity)).trans hcut

theorem heightShort_zero (Y : Ordinates) (γ : ℕ → ℝ) (hγ : ∀ i, 1≤γ i)
    (hu : ∀ i,Y.y i=phi (γ i)) (a : ℝ→ℝ) (ell d : ℝ) (helld : ell < d)
    (hshort : Tendsto (Y.shortDensity d) atTop (𝓝 0)) :
    Tendsto (fun T => (Y.heightShort γ (a T) T ell:ℝ)/phi T) atTop (𝓝 0) := by
  have hlog := tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have ht := ((tendsto_const_nhds (x:=(1:ℝ))).add hlog).mul_const ell
  have hc : ∀ᶠ T in atTop, (1+(Real.log T)⁻¹)*ell < d := by
    apply ht.eventually_lt_const
    simpa using helld
  apply squeeze_zero' _ _ (hshort.comp phi_infty)
  · filter_upwards [phi_infty.eventually (eventually_gt_atTop 0)] with T hT
    exact div_nonneg (Nat.cast_nonneg _) hT.le
  · filter_upwards [eventually_gt_atTop (1:ℝ),hc,phi_infty.eventually (eventually_gt_atTop 0)] with T hT hc hp
    exact div_le_div_of_nonneg_right (by exact_mod_cast Y.heightShort_le γ hγ hu (a:=a T) hT hc.le) hp.le

#print axioms simplicity_of_short
#print axioms heightShort_zero
end Ordinates
end Work2.W10
