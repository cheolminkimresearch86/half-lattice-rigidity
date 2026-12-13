module

public import W14TensorThreshold

@[expose] public section

/-! The zero-centred member of the tensor family controls the physical
factorial count on a unit cell. A single call at accuracy one suffices. -/
open MeasureTheory Finset
namespace Work2.Arithmetic.CountBridge
open Work2.Arithmetic Work2.Model

noncomputable def cellProbe (n : ℕ) : SchwartzMap (Coordinates n) ℂ :=
  (Band.taperSchwartz (n:=n) (a:=1/64) (by norm_num)).choose

def cellProbeCap (n : ℕ) : ℕ := 1+(Cutoffs.chiDecayBound 4*64^4)^n*4^n

theorem cellProbe_apply {n : ℕ} (x : Coordinates n) :
    cellProbe n x = ∏ i, (Cutoffs.chi ((1/64)*x i):ℂ) :=
  (Band.taperSchwartz (n:=n) (a:=1/64) (by norm_num)).choose_spec.1 x

theorem cellProbe_chi_lower {x : ℝ} (hx : 0≤x) (hu : x≤1) :
    1/2 ≤ Cutoffs.chi ((1/64)*x) := by
  have hh := (abs_le.mp (Cutoffs.chi_error ((1/64)*x))).2
  rw [abs_of_nonneg (by positivity : 0≤(1/64:ℝ)*x)] at hh
  nlinarith [Real.pi_lt_four,Real.pi_pos]

theorem cellProbe_nonneg {n : ℕ} (x : Coordinates n) : 0 ≤ (cellProbe n x).re := by
  rw [cellProbe_apply,←Complex.ofReal_prod,Complex.ofReal_re]
  exact prod_nonneg (fun _ _ => Cutoffs.chi_nonneg _)

theorem cellProbe_lower {n : ℕ} (x : Coordinates n) (hx : ∀ i, x i ∈ Set.Ico (0:ℝ) 1) :
    (1/2:ℝ)^n ≤ (cellProbe n x).re := by
  rw [cellProbe_apply,←Complex.ofReal_prod,Complex.ofReal_re]
  have hh := prod_le_prod₀ (s:=univ) (fun _ _ => by norm_num : ∀ i : Fin n, i∈univ → (0:ℝ)≤1/2)
    (fun i _ => cellProbe_chi_lower (hx i).1 (hx i).2.le)
  simpa only [prod_const,card_univ,Fintype.card_fin] using hh

theorem cellProbe_strict {n : ℕ} (hn : n≤4) : StrictTest (cellProbe n) := by
  have hb : ∀ ξ ∈ tsupport (fourier (cellProbe n)), bandwidth ξ ≤ n*(1/64:ℝ) :=
    (Band.taperSchwartz (n:=n) (a:=1/64) (by norm_num)).choose_spec.2
  have hu : (n:ℝ)*(1/64)<2 := by linarith [show (n:ℝ)≤4 by exact_mod_cast hn]
  refine ⟨?_,fun ξ hξ => (hb ξ hξ).trans_lt hu⟩
  refine (isCompact_univ_pi (fun _ : Fin n => isCompact_Icc (a:=(-2:ℝ)) (b:=2))).of_isClosed_subset
    (isClosed_tsupport _) ?_
  intro ξ hξ i _
  exact abs_le.mp ((single_le_sum (fun j _ => abs_nonneg (ξ j)) (mem_univ i)).trans
    ((hb ξ hξ).trans hu.le))

theorem cellProbe_sine (n : ℕ) :
    ‖sineTest (cellProbe n)‖ ≤ ((Cutoffs.chiDecayBound 4:ℝ)*64^4)^n*4^n := by
  refine le_trans (sine_functional_decay (cellProbe n) (ε:=((Cutoffs.chiDecayBound 4:ℝ)*64^4)^n) ?_)
    (mul_le_mul_of_nonneg_left (referenceWeight_bound _) (by positivity))
  intro x
  have h := explicit_taper_decay (a:=1/64) (by norm_num) x
  have he (u : ℝ) : (1+‖u‖)^(-(4:ℝ)) = 1/(1+|u|)^4 := by
    rw [Real.norm_eq_abs,Real.rpow_neg (by positivity),one_div]
    exact congrArg Inv.inv (Real.rpow_natCast _ 4)
  rw [show max 1 ((1/64:ℝ)⁻¹)=64 by norm_num] at h
  simpa only [he,taper,cellProbe_apply,Complex.ofReal_prod] using h

theorem cellProbe_physical {n : ℕ} (rh : RiemannHypothesis) (hn : n≤4)
    {N : (Fin n → ℚ) → ℕ → ℕ → ℕ} (hN : TensorModulusSpec rh n N)
    {T : ℝ} (ht : (N 0 64 1:ℝ)≤T) :
    ‖physicalTest (actual_normalizedCounting rh) (cellProbe n) T‖ ≤ (cellProbeCap n:ℝ) := by
  have hw : (∑ i : Fin n, (|(0 : Fin n → ℚ) i| + 1/((64:ℕ):ℚ)))<2 := by
    simp only [Pi.zero_apply,abs_zero,zero_add,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
    linarith [show (n:ℚ) ≤ 4 by exact_mod_cast hn]
  have hh := hN 0 64 1 (by norm_num) (by norm_num) hw (cellProbe n) (cellProbe_strict hn)
    (fun x => by simp [cellProbe_apply,modulation]) T ht
  rw [Nat.cast_one,div_one] at hh
  apply (norm_le_norm_sub_add _ (sineTest (cellProbe n))).trans
  refine (add_le_add hh (cellProbe_sine n)).trans_eq ?_
  simp only [cellProbeCap,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

#print axioms cellProbe_strict
#print axioms cellProbe_nonneg
#print axioms cellProbe_lower
#print axioms cellProbe_sine
#print axioms cellProbe_physical
end Work2.Arithmetic.CountBridge
