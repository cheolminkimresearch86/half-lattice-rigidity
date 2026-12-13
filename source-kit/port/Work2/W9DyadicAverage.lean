module

public import Work2.W9SchwartzOverlap
public import Work2.RiemannCountReduction

@[expose] public section

/-! Cumulative unfolded averages from dyadic physical-height blocks. Exact
telescoping by halving the upper height leaves a single bounded initial interval. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Work2.Arithmetic
open W10 Model

def dyadicAverage (g : ℝ→ℂ) (T : ℝ) :=
  (∫ u in Ioc (phi T) (phi (2*T)),g u)/((phi (2*T)-phi T:ℝ):ℂ)

private theorem phi_nonneg_one {T : ℝ} (hT : 1≤T) : 0≤phi T := by
  have h := phi_strict.monotoneOn (show 1∈Ici (1:ℝ) from (show (1:ℝ)≤1 by rfl)) hT hT
  simpa [phi] using h

theorem dyadic_error_bound (g : ℝ→ℂ) (hi : ∀ V : ℝ,0≤V → IntegrableOn g (Ioc 0 V))
    (T0 eps : ℝ) (hT0 : 2≤T0) (he : 0≤eps)
    (hb : ∀ T≥T0, ‖dyadicAverage g T‖≤eps) :
    ∀ H≥T0, ‖∫ u in Ioc 0 (phi H),g u‖ ≤ eps*phi H +
      ∫ u in Ioc 0 (phi (2*T0)),‖g u‖ := by
  intro H hH
  let B := ∫ u in Ioc 0 (phi (2*T0)),‖g u‖
  have induction_bound : ∀ k : ℕ, ∀ H : ℝ, ⌈H⌉₊=k → T0≤H →
      ‖∫ u in Ioc 0 (phi H),g u‖ ≤ eps*phi H+B := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro H hk hH
      have hp := phi_nonneg_one (show 1≤H by linarith)
      by_cases hsmall : H≤2*T0
      · have hle := phi_strict.monotoneOn (show 1≤H by linarith) (show 1≤2*T0 by linarith) hsmall
        have hsmall' := setIntegral_mono_set (hi _ (hp.trans hle)).norm
          (ae_of_all _ fun _ => norm_nonneg _) (Filter.Eventually.of_forall (show Ioc 0 (phi H) ⊆ Ioc 0 (phi (2*T0)) from Ioc_subset_Ioc le_rfl hle))
        have hnorm := norm_integral_le_integral_norm (μ:=volume.restrict (Ioc 0 (phi H))) g
        exact hnorm.trans (hsmall'.trans (le_add_of_nonneg_left (mul_nonneg he hp)))
      · have ht : T0≤H/2 := by linarith
        have hk' : ⌈H/2⌉₊<k := by
          have hc := Nat.ceil_lt_add_one (show 0≤H/2 by linarith)
          have hd : H≤(k:ℝ) := hk ▸ Nat.le_ceil H
          exact_mod_cast (show (⌈H/2⌉₊:ℝ)<(k:ℝ) by linarith)
        have ih' := ih _ hk' (H/2) rfl ht
        have hlt : phi (H/2)<phi H := phi_strict (show 1≤H/2 by linarith)
          (show 1≤H by linarith) (by linarith)
        have hl := phi_nonneg_one (show 1≤H/2 by linarith)
        have half := hb (H/2) ht
        unfold dyadicAverage at half
        rw [show 2*(H/2)=H by ring,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hlt)] at half
        have hm := (div_le_iff₀ (sub_pos.mpr hlt)).mp half
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mpr (hi _ hl))
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).mpr
            ((hi _ hp).mono_set (Ioc_subset_Ioc hl le_rfl)))
        rw [intervalIntegral.integral_of_le hl,intervalIntegral.integral_of_le hlt.le,
          intervalIntegral.integral_of_le hp] at hsplit
        rw [←hsplit]
        apply (norm_add_le _ _).trans
        linarith
  exact induction_bound _ H rfl hH

theorem cumulative_zero_of_dyadic (g : ℝ→ℂ) (hi : ∀ V : ℝ,0≤V → IntegrableOn g (Ioc 0 V))
    (ht : Tendsto (dyadicAverage g) atTop (𝓝 0)) :
    Tendsto (fun V : ℝ => (∫ u in Ioc 0 V,g u)/(V:ℂ)) atTop (𝓝 0) := by
  rw [← phi_map_atTop,tendsto_map'_iff]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨S,hS⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp ht (ε/2) (by linarith))
  let T := max S 2
  have h := dyadic_error_bound g hi T (ε/2) (le_max_right _ _) (by linarith)
    (fun t ht => by simpa [dist_zero_right] using (hS t ((le_max_left S 2).trans ht)).le)
  let B := ∫ u in Ioc 0 (phi (2*T)),‖g u‖
  have hlim : Tendsto (fun H : ℝ => B/(phi H)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop phi_infty
  filter_upwards [eventually_ge_atTop T,phi_infty.eventually_gt_atTop (0:ℝ),
    hlim.eventually_lt_const (show 0<ε/2 by linarith)] with H hH hp hsmall
  change dist ((∫ u in Ioc 0 (phi H),g u)/((phi H:ℝ):ℂ)) 0<ε
  rw [dist_zero_right,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  apply (div_lt_iff₀ hp).mpr
  have h' := h H hH
  have h'' := (div_lt_iff₀ hp).mp hsmall
  change ‖∫ u in Ioc 0 (phi H),g u‖ ≤ _+B at h'
  linarith

theorem signed_limit_of_dyadic {n : ℕ} (h : normalizedCounting) (hg : (ordinates h).SignedCellGrowth)
    (F : SchwartzMap (Coordinates n) ℂ) {z : ℂ}
    (ht : Tendsto (dyadicAverage (signedTuple h F)) atTop (𝓝 z)) :
    Tendsto (signedTest h F) atTop (𝓝 z) := by
  let g := signedTuple h F
  have hi (V : ℝ) (hv : 0≤V) : IntegrableOn g (Ioc 0 V) :=
    (integrable_window_tuples h hg F (V:=max 1 V) (le_max_left _ _)).2.mono_set
      (Ioc_subset_Ioc le_rfl (le_max_right _ _))
  have hj (V : ℝ) (hv : 0≤V) : IntegrableOn (fun u => g u-z) (Ioc 0 V) :=
    (hi V hv).sub (integrableOn_const measure_Ioc_lt_top.ne)
  have ht' : Tendsto (dyadicAverage (fun u => g u-z)) atTop (𝓝 0) := by
    have HH := ht.sub (tendsto_const_nhds (x:=z))
    rw [sub_self] at HH
    apply HH.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    have ha := phi_nonneg_one hT.le
    have hp : phi T<phi (2*T) := phi_strict hT.le (show 1≤2*T by linarith) (by linarith)
    have hI := (hi _ (ha.trans hp.le)).mono_set (Ioc_subset_Ioc ha le_rfl)
    unfold dyadicAverage
    rw [integral_sub hI (integrableOn_const measure_Ioc_lt_top.ne),setIntegral_const,Real.volume_real_Ioc_of_le hp.le,
      Complex.real_smul,sub_div,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hp.ne'))]
  have H := (cumulative_zero_of_dyadic _ hj ht').add (tendsto_const_nhds (x:=z))
  rw [zero_add] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with V hv
  change (∫ u in Ioc 0 V,g u-z)/(V:ℂ)+z = _
  rw [integral_sub (hi _ hv.le) (integrableOn_const measure_Ioc_lt_top.ne),setIntegral_const,
    Real.volume_real_Ioc_of_le hv.le,sub_zero,Complex.real_smul,sub_div,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hv.ne'),sub_add_cancel]
  rfl

#print axioms dyadic_error_bound
#print axioms signed_limit_of_dyadic
end Work2.Arithmetic
