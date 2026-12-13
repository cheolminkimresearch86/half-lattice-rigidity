module

public import Work2.W10Height

@[expose] public section

/-! BGST (1.2), (1.4) at the origin. Signed bin convention is open on the
left and closed on the right. The normalization is T log(T)/(2π). -/
noncomputable section
open Filter Finset Set
open scoped Topology
namespace Work2.W10

def lowerCut (T : ℝ) := T/(Real.log T)^2

theorem lowerCut_infty : Tendsto lowerCut atTop atTop := by
  have ht : Tendsto (fun T : ℝ => Real.log T^2/T) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have ht' := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
    (show Tendsto _ _ (𝓝 (0:ℝ)) ∧ ∀ᶠ T : ℝ in atTop, Real.log T^2/T ∈ Set.Ioi 0 from
      ⟨ht, by filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
              have := Real.log_pos hT
              exact div_pos (sq_pos_of_pos this) (by linarith)⟩))
  unfold lowerCut
  simpa [Function.comp_def,inv_div] using ht'

theorem cutoff_ratio : Tendsto (fun T => phi (lowerCut T)/phi T) atTop (𝓝 0) := by
  have hhigh : ∀ᶠ T : ℝ in atTop, 1 ≤ Real.log T := Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  have hpos := lowerCut_infty.eventually (eventually_ge_atTop (1:ℝ))
  have ht := (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).pow 2
  simp only [zero_pow (by decide : 2≠0)] at ht
  apply squeeze_zero' _ _ ht
  · filter_upwards [eventually_gt_atTop (1:ℝ),hpos] with T hT hL
    have := Real.log_nonneg hL
    have := Real.log_pos hT
    have : 0≤lowerCut T := by linarith
    unfold phi
    positivity
  · filter_upwards [eventually_gt_atTop (1:ℝ),hpos,hhigh] with T hT hL hlog
    have hl : Real.log T ≠ 0 := by linarith
    have ht0 : 0<T := by linarith
    have hLT : lowerCut T ≤ T := by
      apply (div_le_iff₀ (sq_pos_of_ne_zero hl)).mpr
      nlinarith [mul_le_mul_of_nonneg_left (show 1≤Real.log T^2 by nlinarith) ht0.le]
    have hh := Real.log_le_log (by linarith : 0<lowerCut T) hLT
    have hphi : 0<phi T := div_pos (mul_pos ht0 (Real.log_pos hT)) (by positivity)
    apply (div_le_iff₀ hphi).mpr
    calc phi (lowerCut T) ≤ (lowerCut T)*Real.log T/(2*Real.pi) :=
           div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by linarith)) (by positivity)
         _ = _ := by change _ = (Real.log T)⁻¹^2 * phi T; unfold lowerCut phi; field_simp

namespace Ordinates

def binPredicate (γ : ℕ→ℝ) (T M delta : ℝ) (i j : ℕ) : Prop :=
  let z := (γ j-γ i)*Real.log T/(2*Real.pi)
  |z| ≤ M ∧ -(delta/2) < z ∧ z ≤ delta/2

def zeroBin (Y : Ordinates) (γ : ℕ→ℝ) (T M delta : ℝ) : ℕ := by
  classical
  exact ∑ i ∈ Y.heightWindow γ (lowerCut T) T,
    ((Y.heightWindow γ (lowerCut T) T).filter (binPredicate γ T M delta i)).card

def pZero (Y : Ordinates) (γ : ℕ→ℝ) (T M delta : ℝ) : ℝ :=
  (Y.zeroBin γ T M delta : ℝ)/phi T

theorem zeroBin_bounds (Y : Ordinates) (γ : ℕ→ℝ) {T M delta : ℝ}
    (hT : 1<T) (hM : 0≤M) (hd : 0<delta) :
    (Y.heightWindow γ (lowerCut T) T).card ≤ Y.zeroBin γ T M delta ∧
    Y.zeroBin γ T M delta ≤ (Y.heightWindow γ (lowerCut T) T).card +
        Y.heightShort γ (lowerCut T) T (delta/2) := by
  classical
  let W := Y.heightWindow γ (lowerCut T) T
  change W.card ≤ ∑ i ∈ W, (W.filter _).card ∧
    ∑ i ∈ W, (W.filter _).card ≤ W.card + ∑ i ∈ W, (W.filter _).card
  have he : W.card = ∑ _i ∈ W, (1:ℕ) := by simp
  rw [he,← Finset.sum_add_distrib]
  constructor
  · apply Finset.sum_le_sum
    intro i hi
    exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi, by simpa [binPredicate,hM] using (show 0 < delta/2 ∧ 0 ≤ delta/2 from ⟨by linarith,by linarith⟩)⟩⟩
  · apply Finset.sum_le_sum
    intro i hi
    apply (Finset.card_le_card (t:={i} ∪ W.filter (fun j => i≠j ∧ |γ j-γ i| * Real.log T/(2*Real.pi) ≤ delta/2)) ?_).trans
    · simpa using Finset.card_union_le ({i}:Finset ℕ) (W.filter (fun j => i≠j ∧ |γ j-γ i| * Real.log T/(2*Real.pi) ≤ delta/2))
    · intro j hj
      by_cases hij : i=j
      · simp [hij]
      · obtain ⟨hj,_,hl,hr⟩ := Finset.mem_filter.mp hj
        refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj,hij,?_⟩)
        have hh := abs_le.mpr ⟨hl.le,hr⟩
        simpa [abs_div,abs_mul,abs_of_pos (Real.log_pos hT),abs_of_pos Real.pi_pos] using hh

theorem heightWindow_eq (Y : Ordinates) (γ : ℕ→ℝ) (hγ : ∀ i, 1≤γ i)
    (hu : ∀ i,Y.y i=phi (γ i)) {a T : ℝ} (ha : 1≤a) (hT : 1≤T) :
    Y.heightWindow γ a T = Y.prefixSites (phi T) \ Y.prefixSites (phi a) := by
  ext i
  have he (u : ℝ) (h : 1≤u) : Y.y i ≤ phi u ↔ γ i≤u := by
    rw [hu,phi_strict.le_iff_le (hγ i) h]
  simp [heightWindow,he a ha,he T hT]
  tauto

theorem window_intensity (Y : Ordinates) (γ : ℕ→ℝ) (hγ : ∀ i, 1≤γ i)
    (hu : ∀ i, Y.y i=phi (γ i))
    (hN : Tendsto (fun V : ℝ => ((Y.prefixSites V).card:ℝ)/V) atTop (𝓝 1)) :
    Tendsto (fun T => ((Y.heightWindow γ (lowerCut T) T).card:ℝ)/phi T) atTop (𝓝 1) := by
  have ht := (hN.comp (phi_infty.comp lowerCut_infty)).mul cutoff_ratio
  simp only [mul_zero] at ht
  have h := (hN.comp phi_infty).sub ht
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),lowerCut_infty.eventually (eventually_gt_atTop 1),
      Real.tendsto_log_atTop.eventually (eventually_gt_atTop 1)] with T hT hL hLog
  have ht0 : 0<T := by linarith
  have hLT : lowerCut T ≤ T := by
    apply (div_le_iff₀ (sq_pos_of_pos (Real.log_pos hT))).mpr
    nlinarith [mul_le_mul_of_nonneg_left (show 1≤Real.log T^2 by nlinarith) ht0.le]
  have hs : Y.prefixSites (phi (lowerCut T)) ⊆ Y.prefixSites (phi T) := by
    intro i hi
    exact (Y.mem_prefix _ _).mpr (((Y.mem_prefix _ _).mp hi).trans (phi_strict.monotoneOn hL.le hT.le hLT))
  have hφL : 0 < phi (lowerCut T) := div_pos (mul_pos (by linarith) (Real.log_pos hL)) (by positivity)
  rw [Y.heightWindow_eq γ hγ hu hL.le hT.le,Finset.card_sdiff_of_subset hs,Nat.cast_sub (Finset.card_le_card hs)]
  simp only [Function.comp_apply]
  change _ / phi T - (_ / phi (lowerCut T))*(phi (lowerCut T)/phi T) = _
  field_simp <;> ring

/-- Exact BGST origin bin including each label's own diagonal. -/
theorem pZero_limit (Y : Ordinates) (γ : ℕ→ℝ) (hγ : ∀ i, 1≤γ i)
    (hu : ∀ i,Y.y i=phi (γ i))
    (hN : Tendsto (fun V : ℝ => ((Y.prefixSites V).card:ℝ)/V) atTop (𝓝 1))
    (M delta d : ℝ) (hM : 1≤M) (hd : 0<delta) (hcut : delta/2<d)
    (hshort : Tendsto (Y.shortDensity d) atTop (𝓝 0)) :
    Tendsto (fun T => Y.pZero γ T M delta) atTop (𝓝 1) := by
  have h := Y.window_intensity γ hγ hu hN
  have hu' := h.add (Y.heightShort_zero γ hγ hu lowerCut (delta/2) d hcut hshort)
  simp only [add_zero] at hu'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h hu' _ _
  · filter_upwards [eventually_gt_atTop (1:ℝ),phi_infty.eventually (eventually_gt_atTop 0)] with T hT hφ
    exact div_le_div_of_nonneg_right (by exact_mod_cast (Y.zeroBin_bounds γ hT (by linarith : 0≤M) hd).1) hφ.le
  · filter_upwards [eventually_gt_atTop (1:ℝ),phi_infty.eventually (eventually_gt_atTop 0)] with T hT hφ
    change _ ≤ _ / phi T + _ / phi T
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (Y.zeroBin_bounds γ hT (by linarith : 0≤M) hd).2) hφ.le

#print axioms pZero_limit
end Ordinates
end Work2.W10
