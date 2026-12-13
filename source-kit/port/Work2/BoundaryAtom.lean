module

public import Work2.ConditionalEdge

@[expose] public section

/-! A finite-window proof that the conditional covariance has no atom at the
Nyquist frequency. A cosine Herglotz representation on the real line is the
explicit interface; it may be supported on any chosen fundamental interval. -/
open MeasureTheory Filter
open scoped Topology BigOperators
namespace Work2.Windows

private theorem window_moment_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Y : ℕ → Ω → ℝ) (hij : ∀ i j, Integrable (fun ω => Y i ω * Y j ω) μ) (m : ℕ) :
    (∫ ω, (centeredWindow Y m ω)^2 ∂μ) =
      (∑ i ∈ Finset.range (2*m), ∑ j ∈ Finset.range (2*m), ∫ ω, Y i ω * Y j ω ∂μ)/(m:ℝ)^2 := by
  simp only [centeredWindow_sq, integral_div]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hij i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hij _ j)]

/-- Positive Gram representation detects an atom via finite windows of vectors
taking the constant value one at the specified atom. -/
theorem boundary_null_of_gram {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSingletonClass A] {ν : Measure Ω} (τ : Measure A) [IsFiniteMeasure τ]
    (Z : ℕ → Ω → ℝ) (C S : ℕ → A → ℝ) (b : A) (hb : ∀ i, C i b = 1)
    (hZ : ∀ i j, Integrable (fun x => Z i x * Z j x) ν)
    (hC : ∀ i j, Integrable (fun x => C i x * C j x) τ)
    (hS : ∀ i j, Integrable (fun x => S i x * S j x) τ)
    (hgram : ∀ i j, (∫ x, Z i x * Z j x ∂ν) =
       (∫ x, C i x * C j x ∂τ) + ∫ x, S i x * S j x ∂τ)
    (hz : Tendsto (fun m => ∫ x, (centeredWindow Z m x)^2 ∂ν) atTop (𝓝 0)) :
    τ {b} = 0 := by
  have hwin (m : ℕ) : (∫ x, (centeredWindow Z m x)^2 ∂ν) =
      (∫ x, (centeredWindow C m x)^2 ∂τ) + ∫ x, (centeredWindow S m x)^2 ∂τ := by
    rw [window_moment_eq _ hZ, window_moment_eq _ hC, window_moment_eq _ hS]
    simp_rw [hgram, Finset.sum_add_distrib]
    ring
  have hbound (m : ℕ) (hm : m ≠ 0) : τ.real {b} ≤ ∫ x, (centeredWindow Z m x)^2 ∂ν := by
    rw [hwin]
    refine le_trans ?_ (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _))
    rw [← integral_indicator_one (measurableSet_singleton b)]
    apply integral_mono ((integrable_const (1:ℝ)).indicator (measurableSet_singleton b))
      (centeredWindow_sq_integrable C hC m)
    intro x
    by_cases hx : x=b
    · subst x
      have hn : (m:ℝ) ≠ 0 := by exact_mod_cast hm
      have hw : centeredWindow C m b = 2 := by
        simp [centeredWindow, hb]
        field_simp
      simp [hw]
    · simp [hx, sq_nonneg]
  apply (measureReal_eq_zero_iff (measure_ne_top τ _)).mp
  apply le_antisymm _ measureReal_nonneg
  apply ge_of_tendsto hz
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact hbound m (by omega)

private noncomputable def modulatedUnit (i : ℕ) (N : ℤ → ℕ) : ℝ :=
  (-1:ℝ)^i * ((N ((2*i : ℕ):ℤ) : ℝ)-1)

private theorem modulatedUnit_window (m : ℕ) (N : ℤ → ℕ) :
    centeredWindow modulatedUnit m N = centeredWindow modulatedEven m N := by
  have hh (i : ℕ) : modulatedUnit i N =
      modulatedEven i N - (-1:ℝ)^i*(1/2) := by dsimp [modulatedUnit, modulatedEven, centeredOccupation]; ring
  unfold centeredWindow
  simp_rw [hh]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_even_alternating]
  ring

private theorem bounded_products {A : Type*} [MeasurableSpace A] (τ : Measure A) [IsFiniteMeasure τ]
    (C : ℕ → A → ℝ) (hm : ∀ i, Measurable (C i)) (hb : ∀ i x, |C i x| ≤ 1) (i j : ℕ) :
    Integrable (fun x => C i x * C j x) τ := by
  refine (integrable_const (1:ℝ)).mono' ((hm i).mul (hm j)).aestronglyMeasurable ?_
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul_of_nonneg_right (hb i _) (abs_nonneg _)).trans (by simpa using hb j x)

/-- Given the Herglotz formula for Cov(Mᵢ,Mⱼ|E), the boundary atom vanishes
at either representative ±1/2. The covariance is centered about the conditional
mean one. The input hcond is local integrability of conditional products. -/
theorem conditional_boundary_atom_zero (Q : Measure (ℤ → ℕ)) (c : ℝ)
    (hij : ∀ i j, Integrable (fun N => centeredOccupation i N * centeredOccupation j N) Q)
    (hcov : PairCovarianceFormula Q c) (E : Set (ℤ → ℕ)) (τ : Measure ℝ) [IsFiniteMeasure τ]
    (hcond : ∀ i j : ℕ, Integrable (fun N : ℤ → ℕ =>
      ((N ((2*i:ℕ):ℤ):ℝ)-1)*((N ((2*j:ℕ):ℤ):ℝ)-1)) (ProbabilityTheory.cond Q E))
    (hrep : ∀ i j : ℕ, (∫ N, ((N ((2*i:ℕ):ℤ):ℝ)-1)*((N ((2*j:ℕ):ℤ):ℝ)-1)
      ∂(ProbabilityTheory.cond Q E)) =
        ∫ t, Real.cos (((i:ℝ)-(j:ℝ))*(2*Real.pi*t)) ∂τ)
    (b : ℝ) (hb : b=1/2 ∨ b= -(1/2)) : τ {b} = 0 := by
  let phase := fun (i : ℕ) (t : ℝ) => (i:ℝ)*(2*Real.pi*t)
  let C := fun (i : ℕ) (t : ℝ) => (-1:ℝ)^i * Real.cos (phase i t)
  let S := fun (i : ℕ) (t : ℝ) => (-1:ℝ)^i * Real.sin (phase i t)
  have hc (i : ℕ) : Real.cos ((i:ℝ)*Real.pi) = (-1)^i := by
    simpa using Real.cos_nat_mul_pi_sub 0 i
  have hC (i j : ℕ) := bounded_products τ C (by intro i; dsimp [C,phase]; fun_prop)
    (by intro i t; simpa [C,abs_mul] using Real.abs_cos_le_one (phase i t)) i j
  have hS (i j : ℕ) := bounded_products τ S (by intro i; dsimp [S,phase]; fun_prop)
    (by intro i t; simpa [S,abs_mul] using Real.abs_sin_le_one (phase i t)) i j
  have hm (i j : ℕ) (N : ℤ → ℕ) : modulatedUnit i N * modulatedUnit j N =
      ((-1:ℝ)^i * (-1)^j) * (((N ((2*i:ℕ):ℤ):ℝ)-1)*((N ((2*j:ℕ):ℤ):ℝ)-1)) := by
    dsimp [modulatedUnit]; ring
  apply boundary_null_of_gram τ modulatedUnit C S b _ _ hC hS
  · intro i j
    simp_rw [hm]
    rw [integral_const_mul, hrep, ← integral_const_mul, ← integral_add (hC i j) (hS i j)]
    apply integral_congr_ae
    apply ae_of_all
    intro t
    dsimp [C,S,phase]
    rw [sub_mul, Real.cos_sub]
    ring
  · simp_rw [modulatedUnit_window]
    exact conditional_even_modulation_tendsto Q c hij hcov E
  · intro i
    have hp : phase i b = (i:ℝ)*Real.pi ∨ phase i b = -((i:ℝ)*Real.pi) := by
      rcases hb with rfl | rfl
      · left; dsimp [phase]; ring
      · right; dsimp [phase]; ring
    dsimp only [C]
    rcases hp with h | h <;> simp [h,hc,← mul_pow]
  · intro i j
    simp_rw [hm]
    exact (hcond _ _).const_mul _

#print axioms boundary_null_of_gram
#print axioms conditional_boundary_atom_zero

end Work2.Windows
