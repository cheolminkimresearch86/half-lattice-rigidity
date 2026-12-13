module

public import Work2.W10FullHeight
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-! Qualitative normalization for the actual zero occurrence count from the
specific arithmetic estimate printed in Appendix B.1. The estimate itself
is an outstanding analytic theorem; it is not declared as an axiom. -/
noncomputable section
open Set Filter
open scoped Topology
namespace Work2.Arithmetic
open W10
def PrintedZeroCount : Prop := ∀ T : ℝ, Real.exp 1 ≤ T →
    |countedAtHeight T - T/(2*Real.pi)*Real.log (T/(2*Real.pi*Real.exp 1))| ≤
    0.10076*Real.log T + 0.24460*Real.log (Real.log T) + 8.08344

theorem normalizedCounting_of_printed (hc : PrintedZeroCount) : normalizedCounting := by
  let b := 2*Real.pi*Real.exp 1
  have hb : 0<b := by dsimp [b];positivity
  let k := (Fintype.card LowLabel:ℝ) + |Real.log b|/(2*Real.pi) + 10
  have hk : 0≤k := by dsimp [k];positivity
  have hlim : Tendsto (fun T : ℝ => (k*(2*Real.pi))/(Real.log T)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hp : ∀ᶠ T : ℝ in atTop, |((Fintype.card (BaseLabel (phi T)):ℝ)/phi T)-1|≤ k*(2*Real.pi)/Real.log T := by
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with T hT
    have h1 : 1≤T := (Real.one_le_exp (by norm_num : (0:ℝ)≤1)).trans hT
    have ht : 0<T := lt_of_lt_of_le zero_lt_one h1
    have hlog : 1≤Real.log T := by simpa using Real.log_le_log (Real.exp_pos 1) hT
    have hlog' : 0<Real.log T := by linarith
    have herr := hc T hT
    have hu := Real.log_le_sub_one_of_pos ht
    have hv := Real.log_le_sub_one_of_pos hlog'
    have herr' : |countedAtHeight T - T/(2*Real.pi)*Real.log (T/b)| ≤ 10*T := by
      apply herr.trans;linarith only [h1,hu,hv]
    have hmain : T/(2*Real.pi)*Real.log (T/b) = phi T - T*(Real.log b/(2*Real.pi)) := by
      rw [Real.log_div ht.ne' hb.ne',phi];ring
    rw [hmain] at herr'
    have hlow : ((lowPrefix T).card:ℝ)≤Fintype.card LowLabel := by exact_mod_cast Finset.card_le_univ _
    have hLow0 : 0≤(Fintype.card LowLabel:ℝ)*T := by positivity
    have hN : |(Fintype.card (BaseLabel (phi T)):ℝ) - phi T|≤k*T := by
      let z := T*(Real.log b/(2*Real.pi))
      let l := ((lowPrefix T).card:ℝ)
      have hl : 0≤l := Nat.cast_nonneg _
      have hlow : l≤(Fintype.card LowLabel:ℝ)*T := by
        apply (show l≤Fintype.card LowLabel by dsimp [l];exact_mod_cast Finset.card_le_univ (lowPrefix T)).trans
        exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1
      have hz : |z|= T*(|Real.log b|/(2*Real.pi)) := by
        dsimp [z]; rw [abs_mul,abs_div,abs_of_pos ht,abs_of_pos (by positivity : (0:ℝ)<2*Real.pi)]
      calc
        _ = |((countedAtHeight T - (phi T-z))+(-l))+(-z)| := by unfold countedAtHeight;dsimp [l];congr 1;ring
        _ ≤ |(countedAtHeight T-(phi T-z))+(-l)|+|-z| := abs_add_le _ _
        _ ≤ (|countedAtHeight T-(phi T-z)| + |-l|)+|-z| :=
          add_le_add_left (abs_add_le _ _) _
        _ ≤ 10*T+(Fintype.card LowLabel:ℝ)*T + T*(|Real.log b|/(2*Real.pi)) := by
          rw [abs_neg,abs_neg,abs_of_nonneg hl,hz]
          exact add_le_add_left (add_le_add herr' hlow) _
        _ = k*T := by dsimp [k];ring
    have hphi : 0<phi T := by unfold phi;positivity
    rw [div_sub_one hphi.ne',abs_div,abs_of_pos hphi]
    apply (div_le_div_of_nonneg_right hN hphi.le).trans_eq
    unfold phi;field_simp <;> ring
  have hh := squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) hp hlim
  have hclose : Tendsto (fun T : ℝ => (Fintype.card (BaseLabel (phi T)):ℝ)/phi T) atTop (𝓝 1) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hh)
  change Tendsto (fun V : ℝ => (Fintype.card (BaseLabel V):ℝ)/V) atTop (𝓝 1)
  rw [←phi_map_atTop]
  exact (Filter.tendsto_map'_iff).2 hclose
end Work2.Arithmetic
