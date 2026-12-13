module

public import Work2.Windows

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-!
# The lower bound on collision intensity

Section 5, equation (14), by a finite-window argument. On the event that one
parity is vacant, the centered even-site average has square asymptotically
at least one quarter in mean. Its unconditional second moment is bounded by
the boundary coefficient plus the diagonal contribution. Only equation (11)
and local product integrability enter the proof.
-/

open Filter MeasureTheory
open scoped BigOperators Topology
namespace Work2.Windows

private theorem split_window (f : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ Finset.range (2*m), f i) =
      (∑ k ∈ Finset.range m, f (2*k)) + ∑ k ∈ Finset.range m, f (2*k+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = (2*m+1)+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp only [Finset.sum_range_succ]
    ring

noncomputable def parityWindow {Ω : Type*} (Y : ℕ → Ω → ℝ) (m r : ℕ) (ω : Ω) : ℝ :=
  (∑ k ∈ Finset.range m, Y (2*k+r) ω)/(m:ℝ)

theorem centeredWindow_split {Ω : Type*} (Y : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    centeredWindow Y m ω = parityWindow Y m 0 ω + parityWindow Y m 1 ω := by
  simp [centeredWindow, parityWindow, split_window, add_div]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

omit [MeasurableSpace Ω] in
private theorem parityWindow_sq (Y : ℕ → Ω → ℝ) (m r : ℕ) (ω : Ω) :
    (parityWindow Y m r ω)^2 = (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
      Y (2*i+r) ω * Y (2*j+r) ω)/(m:ℝ)^2 := by
  rw [parityWindow, div_pow, pow_two, Finset.sum_mul_sum]

private theorem parity_sq_integrable (Y : ℕ → Ω → ℝ)
    (hij : ∀ i j, Integrable (fun ω => Y i ω * Y j ω) μ) (m r : ℕ) :
    Integrable (fun ω => (parityWindow Y m r ω)^2) μ := by
  simp only [parityWindow_sq]
  apply Integrable.div_const
  apply integrable_finsetSum
  intro i _
  exact integrable_finsetSum _ fun j _ => hij _ _

theorem even_site_second_moment_le (Y : ℕ → Ω → ℝ) (K : ℕ → ℕ → ℝ) (d : ℝ)
    (hij : ∀ i j, Integrable (fun ω => Y i ω * Y j ω) μ)
    (hcov : ∀ i j, (∫ ω, Y i ω * Y j ω ∂μ) =
      (if i = j then (1/2 : ℝ) else 0) - (K i j)^2/4 + d * (-1)^i * (-1)^j)
    (m : ℕ) (hm : m ≠ 0) :
    (∫ ω, (parityWindow Y m 0 ω)^2 ∂μ) ≤ d + (1/(m:ℝ))/2 := by
  let R := Finset.range m
  have hrow (i : ℕ) :
      Integrable (fun ω => ∑ j ∈ R, Y (2*i) ω * Y (2*j) ω) μ :=
    integrable_finsetSum _ fun j _ => hij _ _
  simp only [parityWindow_sq, Nat.add_zero, integral_div]
  rw [integral_finsetSum R (fun i _ => hrow i)]
  simp_rw [integral_finsetSum R (fun j _ => hij _ _)]
  have hn : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  apply (div_le_iff₀ (sq_pos_of_pos hn)).2
  have hentry (i j : ℕ) : (∫ ω, Y (2*i) ω * Y (2*j) ω ∂μ) ≤
      (if i=j then (1/2 : ℝ) else 0) + d := by
    rw [hcov]
    simp only [pow_mul, even_two.neg_one_pow, one_pow, mul_one,
      Nat.mul_right_inj (by decide : (2:ℕ) ≠ 0)]
    nlinarith [sq_nonneg (K (2*i) (2*j))]
  calc
    _ ≤ ∑ i ∈ R, ∑ j ∈ R, ((if i=j then (1/2 : ℝ) else 0) + d) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = ∑ _i ∈ R, ((1/2:ℝ) + m*d) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_add_distrib]
      simp [R, Finset.mem_range.mp hi, nsmul_eq_mul]
    _ = _ := by
      simp [R, nsmul_eq_mul]
      field_simp <;> ring

private theorem vacancy_penalty (x w t : ℝ) (ht : 0 < t)
    (hv : x = -(1/2) ∨ x = w + 1/2) :
    (1/4:ℝ) ≤ x^2 + t + w^2/(4*t) := by
  rcases hv with rfl | rfl
  · have := div_nonneg (sq_nonneg w) (by positivity : (0:ℝ) ≤ 4*t)
    nlinarith
  · have h := sq_nonneg (w+2*t)
    have h' : 0 ≤ w + t + w^2/(4*t) := by
      have hh : -(w+t) ≤ w^2/(4*t) := (le_div_iff₀ (by positivity)).2 (by nlinarith)
      linarith
    nlinarith [sq_nonneg w]

private theorem parityWindow_vacant {N : ℤ → ℕ} (m r : ℕ) (hm : m ≠ 0)
    (hr : r < 2) (h : N ∈ vacant (r:ℤ)) :
    parityWindow (fun i (N : ℤ → ℕ) => (N (i:ℤ) : ℝ) - 1/2) m r N = -(1/2) := by
  have hn : (m:ℝ) ≠ 0 := by exact_mod_cast hm
  have hz (i : ℕ) : N ((2*i+r : ℕ) : ℤ) = 0 := by
    apply h
    push_cast
    omega
  unfold parityWindow
  simp only [hz, Nat.cast_zero, zero_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp <;> ring

/-- An elementary derivation of equation (14) from the centered occupation
pair formula (11). Here d denotes its alternating coefficient c/2. -/
theorem boundary_mass_ge_parity_quarter (Q : Measure (ℤ → ℕ)) [IsProbabilityMeasure Q]
    (K : ℕ → ℕ → ℝ) (d : ℝ)
    (hij : ∀ i j : ℕ, Integrable (fun N : ℤ → ℕ =>
      ((N i : ℝ) - 1/2) * ((N j : ℝ) - 1/2)) Q)
    (hcov : ∀ i j : ℕ, (∫ N, ((N i : ℝ) - 1/2) * ((N j : ℝ) - 1/2) ∂Q) =
      (if i = j then (1/2 : ℝ) else 0) - (K i j)^2/4 + d * (-1)^i * (-1)^j) :
    Q.real (vacant 1 ∪ vacant 0)/4 ≤ d := by
  let E := vacant 1 ∪ vacant 0
  let Y := fun i : ℕ => fun N : ℤ → ℕ => (N (i:ℤ) : ℝ) - 1/2
  have hmE : MeasurableSet E := (measurableSet_vacant 1).union (measurableSet_vacant 0)
  have hforall (t : ℝ) (ht : 0 < t) : Q.real E/4 ≤ d+t := by
    have hbound (m : ℕ) (hm : m ≠ 0) :
        Q.real E/4 ≤ d + (1/(m:ℝ))/2 + t + (1/(m:ℝ))/(4*t) := by
      let X := parityWindow Y m 0
      let W := centeredWindow Y m
      have hx : Integrable (fun N => (X N)^2) Q := parity_sq_integrable Y hij _ _
      have hw : Integrable (fun N => (W N)^2) Q := centeredWindow_sq_integrable Y hij _
      have hI : (∫ N, E.indicator (fun _ => (1/4:ℝ)) N ∂Q) ≤
          ∫ N, (X N)^2 + t + (W N)^2/(4*t) ∂Q := by
        apply integral_mono ((integrable_const _).indicator hmE)
          ((hx.add (integrable_const _)).add (hw.div_const _))
        intro N
        by_cases he : N ∈ E
        · rw [Set.indicator_of_mem he]
          apply vacancy_penalty _ _ t ht
          rcases he with he | he
          · right
            have hsplit := centeredWindow_split Y m N
            have ho := parityWindow_vacant m 1 hm (by decide) he
            change parityWindow Y m 1 N = _ at ho
            change parityWindow Y m 0 N = centeredWindow Y m N + 1/2
            linarith
          · left
            exact parityWindow_vacant m 0 hm (by decide) he
        · rw [Set.indicator_of_notMem he]
          exact add_nonneg (add_nonneg (sq_nonneg _) ht.le) (div_nonneg (sq_nonneg _) (by positivity))
      have hxt : Integrable (fun N => (X N)^2 + t) Q := hx.add (integrable_const t)
      have hwd : Integrable (fun N => (W N)^2/(4*t)) Q := hw.div_const _
      rw [integral_indicator_const _ hmE, smul_eq_mul, integral_add hxt hwd,
        integral_add hx (integrable_const t), integral_const, show Q.real Set.univ = 1 by simp [measureReal_def], one_smul, integral_div] at hI
      have hX := even_site_second_moment_le Y K d hij hcov m hm
      have hW := even_window_second_moment_le Y K d hij hcov m
      have hWt := div_le_div_of_nonneg_right hW (by positivity : 0 ≤ 4*t)
      change (∫ N, X N ^ 2 ∂Q) ≤ _ at hX
      change (∫ N, W N ^ 2 ∂Q)/(4*t) ≤ _ at hWt
      linarith
    have hlim : Tendsto (fun m : ℕ => d + (1/(m:ℝ))/2 + t + (1/(m:ℝ))/(4*t)) atTop (𝓝 (d+t)) := by
      simpa using (((tendsto_const_nhds (x := d)).add
        (tendsto_one_div_atTop_nhds_zero_nat.div_const 2)).add
        (tendsto_const_nhds (x := t))).add (tendsto_one_div_atTop_nhds_zero_nat.div_const (4*t))
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact hbound m (by omega)
  apply le_of_not_gt
  intro h
  change d < Q.real E/4 at h
  have ht : 0 < (Q.real E/4 - d)/2 := by linarith
  have hsmall := hforall _ ht
  linarith

#print axioms even_site_second_moment_le
#print axioms boundary_mass_ge_parity_quarter

end Work2.Windows
