module

public import Work2.W12CountLabels

@[expose] public section

/-! Qualitative counting from the two classical estimates that Zeta23 proves.
The dyadic input is summed down to a bounded initial height by strong induction.
The second input includes endpoints through padding and finite additivity. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Finset Classical
open scoped Topology
namespace Work2.Arithmetic.CountBridge
open Work2.Arithmetic Work2.W10

/-- The two fields of the upstream Riemann–von Mangoldt theorem, using physical ordinates. -/
structure SourceCount : Prop where
  main : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |(stripCount T (2*T):ℝ)-T/(2*Real.pi)*(Real.log (T/(2*Real.pi))+2*Real.log 2-1)| ≤ C*Real.log T
  local_count : ∃ A : ℝ, 1≤A ∧ ∀ t : ℝ, (stripCount t (t+1):ℝ) ≤ A*Real.log (|t|+3)

private def R (T : ℝ) : ℝ := (stripCount 1 T:ℝ)-phi T

theorem cumulative_count (rh : RiemannHypothesis) (hc : SourceCount) :
    ∃ K : ℝ, 0≤K ∧ ∀ᶠ T : ℝ in atTop, |(stripCount 1 T:ℝ)-phi T|≤K*T := by
  obtain ⟨C,T₀,main⟩ := hc.main
  let A := max T₀ 2
  let b := (Real.log (2*Real.pi)+1)/(2*Real.pi)
  let k := |C|+|b|
  have hA : 2≤A := le_max_right _ _
  have step (T : ℝ) (hT : A≤T) : |R (2*T)-R T|≤k*T := by
    have ht : 0<T := by linarith
    have hl := main T ((le_max_left _ _).trans hT)
    have he : T/(2*Real.pi)*(Real.log (T/(2*Real.pi))+2*Real.log 2-1) =
        phi (2*T)-phi T-T*b := by
      rw [Real.log_div ht.ne' (by positivity : 2*Real.pi≠0)]
      simp only [phi,b,Real.log_mul (by norm_num : (2:ℝ)≠0) ht.ne']
      ring
    rw [he] at hl
    have hcnt : (stripCount 1 T:ℝ)+(stripCount T (2*T):ℝ)=(stripCount 1 (2*T):ℝ) := by
      exact_mod_cast stripCount_add rh (by norm_num : (0:ℝ)≤1) (show 1≤T by linarith) (by linarith : T≤2*T)
    have hid : R (2*T)-R T=((stripCount T (2*T):ℝ)-(phi (2*T)-phi T-T*b))-(T*b) := by
      dsimp [R];linarith
    rw [hid]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos ht]
    have hb := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.log_nonneg (show 1≤T by linarith))
    have hd := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ht) (abs_nonneg C)
    dsimp only [k]
    nlinarith [hl,abs_nonneg C]
  let B : ℝ := (stripCount 1 (2*A):ℝ)+phi (2*A)
  let K := max k B
  have hk : 0≤k := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hK : 0≤K := hk.trans (le_max_left _ _)
  refine ⟨K,hK,Filter.eventually_atTop.mpr ⟨A,?_⟩⟩
  have bound : ∀ n : ℕ, ∀ T : ℝ, ⌈T⌉₊=n → A≤T → |R T|≤K*T := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro T hn hT
      by_cases hs : T≤2*A
      · have hm : (stripCount 1 T:ℝ)≤(stripCount 1 (2*A):ℝ) := by
          exact_mod_cast stripCount_mono rh (by norm_num : (0:ℝ)≤1) le_rfl hs
        have hp := phi_strict.monotoneOn (show 1≤T by linarith) (show 1≤2*A by linarith) hs
        have hp0 : 0≤phi T := div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))) (by positivity)
        have hsmall : |R T|≤B := by
          apply abs_le.mpr
          dsimp [B,R]
          constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (stripCount 1 T)]
        exact hsmall.trans ((le_max_right _ _).trans (le_mul_of_one_le_right hK (by linarith)))
      · have hhalf : A≤T/2 := by linarith
        have hn' : ⌈T/2⌉₊<n := by
          have hco := Nat.ceil_lt_add_one (show 0≤T/2 by linarith)
          have hd : T≤(n:ℝ) := hn ▸ Nat.le_ceil T
          exact_mod_cast (show (⌈T/2⌉₊:ℝ)<(n:ℝ) by linarith)
        have hbase := ih _ hn' (T/2) rfl hhalf
        have hd := step (T/2) hhalf
        rw [show 2*(T/2)=T by ring] at hd
        have hb := abs_add_le (R T-R (T/2)) (R (T/2))
        rw [sub_add_cancel] at hb
        have hh := mul_le_mul_of_nonneg_right (show k≤K from le_max_left _ _) (by linarith : 0≤T/2)
        linarith
  exact fun T hT => bound _ T rfl hT

theorem normalizedCounting_of_source (rh : RiemannHypothesis) (hc : SourceCount) : normalizedCounting := by
  obtain ⟨K,_,hcount⟩ := cumulative_count rh hc
  have hlim : Tendsto (fun T : ℝ => (K*(2*Real.pi))/(Real.log T)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hp : ∀ᶠ T : ℝ in atTop, |((Fintype.card (BaseLabel (phi T)):ℝ)/phi T)-1|≤ K*(2*Real.pi)/Real.log T := by
    filter_upwards [eventually_gt_atTop (1:ℝ),hcount] with T ht hn
    have ht0 : 0<T := zero_lt_one.trans ht
    have hl := Real.log_pos ht
    have hphi : 0<phi T := by unfold phi;positivity
    rw [base_card_as_strip rh ht.le,div_sub_one hphi.ne',abs_div,abs_of_pos hphi]
    apply (div_le_div_of_nonneg_right hn hphi.le).trans_eq
    unfold phi;field_simp <;> ring
  have hh := squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) hp hlim
  have hclose : Tendsto (fun T : ℝ => (Fintype.card (BaseLabel (phi T)):ℝ)/phi T) atTop (𝓝 1) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hh)
  change Tendsto (fun V : ℝ => (Fintype.card (BaseLabel V):ℝ)/V) atTop (𝓝 1)
  rw [←phi_map_atTop]
  exact (Filter.tendsto_map'_iff).2 hclose

theorem count_padded (rh : RiemannHypothesis) {A : ℝ} (hA : 1≤A)
    (hc : ∀ t : ℝ, (stripCount t (t+1):ℝ) ≤ A*Real.log (|t|+3))
    {S T : ℝ} (hS : 0≤S) (m : ℕ) (ht : T≤S+m) :
    (stripCount S T:ℝ) ≤ m*A*Real.log (S+m+3) := by
  have H (n : ℕ) : (stripCount S (S+n):ℝ)≤n*A*Real.log (S+n+3) := by
    induction n with
    | zero => simp [stripCount_sum rh hS,posSites]
    | succ n ih =>
      have H := hc (S+n)
      rw [abs_of_nonneg (by positivity : 0≤S+(n:ℝ))] at H
      have he := stripCount_add rh hS (by linarith [Nat.cast_nonneg (α:=ℝ) n] : S≤S+n)
        (by linarith : S+(n:ℝ)≤S+n+1)
      rw [Nat.cast_succ,←add_assoc,←he,Nat.cast_add]
      have hlog := Real.log_le_log (by positivity : 0<S+(n:ℝ)+3) (by linarith : S+(n:ℝ)+3≤S+n+1+3)
      have hA0 : 0≤A := zero_le_one.trans hA
      have H1 := mul_le_mul_of_nonneg_left hlog (mul_nonneg (Nat.cast_nonneg n) hA0)
      have H2 := mul_le_mul_of_nonneg_left hlog hA0
      linarith
  exact (show (stripCount S T:ℝ)≤(stripCount S (S+m):ℝ) by exact_mod_cast stripCount_mono rh hS le_rfl ht).trans (H m)

#print axioms cumulative_count
#print axioms normalizedCounting_of_source
#print axioms count_padded
end Work2.Arithmetic.CountBridge
