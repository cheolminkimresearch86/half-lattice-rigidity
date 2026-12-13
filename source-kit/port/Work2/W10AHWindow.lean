module

public import Work2.ArithmeticOrdinatesBase

public import Work2.W10AH

@[expose] public section

/-! Comparison of physical and unfolded pair distances on the moving ordinary
AH window, using a cutoff four times the height of the anchor. -/
noncomputable section
open Filter Set
open scoped Topology
namespace Work2.W10

def physical (T u t : ℝ) := (u-t)*Real.log T/(2*Real.pi)

theorem AH_window_approx {M eps : ℝ} (hM : 0<M) (heps : 0<eps) :
    ∀ᶠ t : ℝ in atTop, ∀ u : ℝ, 1≤u → |phi u-phi t|≤M →
      lowerCut (4*t)<t ∧ lowerCut (4*t)<u ∧ t≤4*t ∧ u≤4*t ∧
      |physical (4*t) u t-(phi u-phi t)| < eps := by
  let A := Real.log 8+1
  have hA : 0<A := by dsimp [A]; have := Real.log_pos (by norm_num : (1:ℝ)<8); linarith
  have hhalf := Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2))
  have hfour : Tendsto (fun t : ℝ => 4*t) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_id
  have hlarge := (Real.tendsto_log_atTop.comp hfour).eventually (eventually_gt_atTop 3)
  filter_upwards [eventually_gt_atTop (max 2 (4*Real.pi*M)),hlarge,
    hhalf.eventually (eventually_gt_atTop (M*A/eps))] with t ht hlog hprec
  have ht1 : 1≤t := by linarith [(le_max_left 2 (4*Real.pi*M)).trans_lt ht]
  have ht0 : 0<t := by linarith
  have hT : 3<Real.log (4*t) := hlog
  change M*A/eps<Real.log (t/2) at hprec
  intro u hu hd
  obtain ⟨z,hz,hch⟩ := phi_chord ht1 hu
  have hz1 : 1≤z := (le_min ht1 hu).trans hz.1
  have hz0 : 0<z := by linarith
  have hlogz := Real.log_nonneg hz1
  have hden : 0<2*Real.pi := by positivity
  have hnum : |u-t| *(Real.log z+1) ≤ M*(2*Real.pi) := by
    rw [hch,abs_div,abs_mul,abs_of_pos (show 0<Real.log z+1 by linarith),abs_of_pos hden,
      div_le_iff₀ hden] at hd
    exact hd
  have hbound : |u-t| ≤ M*(2*Real.pi) := by nlinarith [mul_nonneg (abs_nonneg (u-t)) hlogz]
  have hut : t/2 ≤ u ∧ u≤2*t := by
    have := (le_max_right 2 (4*Real.pi*M)).trans_lt ht
    constructor <;> linarith [(abs_le.mp hbound).1,(abs_le.mp hbound).2]
  have hzu : t/2≤z := (le_min (by linarith) hut.1).trans hz.1
  have hzo : z≤2*t := hz.2.trans (max_le (by linarith) hut.2)
  have hcut : lowerCut (4*t)<t/2 := by
    apply (div_lt_iff₀ (sq_pos_of_pos (by linarith : 0<Real.log (4*t)))).mpr
    nlinarith [mul_lt_mul_of_pos_right (show (8:ℝ)<Real.log (4*t)^2 by nlinarith) ht0]
  refine ⟨hcut.trans_le (by linarith),hcut.trans_le hut.1,by linarith,by linarith [hut.2],?_⟩
  have hDiff : |Real.log (4*t)-(Real.log z+1)| ≤ A := by
    have hlow := Real.log_le_log hz0 (show z≤4*t by linarith)
    have htt : 4*t≤8*z := by linarith
    have hhi := Real.log_le_log (by positivity : 0<4*t) htt
    rw [Real.log_mul (by norm_num) hz0.ne'] at hhi
    have := Real.log_pos (by norm_num : (1:ℝ)<8)
    apply abs_le.mpr; dsimp [A]; constructor <;> linarith
  have hp := (div_lt_iff₀ heps).mp (hprec.trans_le (Real.log_le_log (by positivity) hzu))
  have hzplus : 0<Real.log z+1 := by linarith
  have hb : |u-t| *A/(2*Real.pi) < eps := by
    apply (div_lt_iff₀ hden).mpr
    apply lt_of_mul_lt_mul_right (a:=Real.log z+1)
    calc |u-t| *A*(Real.log z+1) = (|u-t| *(Real.log z+1))*A := by ring
         _ ≤ M*(2*Real.pi)*A := mul_le_mul_of_nonneg_right hnum hA.le
         _ < eps*(2*Real.pi)*(Real.log z+1) := by
           nlinarith [mul_lt_mul_of_pos_right hp hden,mul_pos heps hden]
    exact hzplus.le
  rw [hch,physical,show (u-t)*Real.log (4*t)/(2*Real.pi) - (u-t)*(Real.log z+1)/(2*Real.pi) =
     (u-t)*(Real.log (4*t)-(Real.log z+1))/(2*Real.pi) by ring,abs_div,abs_mul,abs_of_pos hden]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDiff (abs_nonneg _)) hden.le).trans_lt hb

#print axioms AH_window_approx
end Work2.W10
