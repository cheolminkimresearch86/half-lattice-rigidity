module

public import Work2.W8PolynomialL1
public import Work2.W8Taper

@[expose] public section

/-! Uniform absolute-cell control of smooth physical cutoffs, independent of the tested law. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Work2.W8
open Model

def coordinateTaper {n : ℕ} (a : ℝ) (x : Coordinates n) := ∏ i, Cutoffs.chi (a*x i)

theorem coordinateTaper_unit {n : ℕ} (a : ℝ) (x : Coordinates n) :
    0 ≤ coordinateTaper a x ∧ coordinateTaper a x ≤ 1 :=
  ⟨Finset.prod_nonneg (fun _ _ => Cutoffs.chi_nonneg _),
   Finset.prod_le_one₀ (fun _ _ => Cutoffs.chi_nonneg _) (fun _ _ => Cutoffs.chi_le_one _)⟩

private theorem prod_error {I : Type*} (s : Finset I) (z : I → ℝ)
    (h₀ : ∀ i, 0≤z i) (h₁ : ∀ i, z i ≤ 1) :
    1 - (∏ i ∈ s, z i) ≤ ∑ i ∈ s, (1-z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    have hp : (∏ j ∈ s,z j) ≤ 1 := Finset.prod_le_one₀ (fun _ _ => h₀ _) (fun _ _ => h₁ _)
    nlinarith [mul_nonneg (sub_nonneg.mpr (h₁ i)) (sub_nonneg.mpr hp)]

def cubeRadius {n : ℕ} (j : Fin n → ℤ) : ℝ := ∑ i, (|(j i:ℝ)|+1)

theorem taper_cube_error {n : ℕ} (a : ℝ) (j : Fin n → ℤ) {x : Coordinates n}
    (hx : x ∈ unitCube j) :
    |1-coordinateTaper a x| ≤ min 1 (2*Real.pi*|a| * cubeRadius j) := by
  have h := coordinateTaper_unit a x
  rw [abs_of_nonneg (sub_nonneg.mpr h.2)]
  apply le_min (by linarith [h.1])
  apply (prod_error Finset.univ _ (fun i => Cutoffs.chi_nonneg (a*x i)) (fun i => Cutoffs.chi_le_one _)).trans
  rw [cubeRadius, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hh := Cutoffs.chi_error (a*x i)
  rw [abs_of_nonneg (sub_nonneg.mpr (Cutoffs.chi_le_one _)),abs_mul] at hh
  have hb : |x i| ≤ |(j i:ℝ)|+1 := by
    apply abs_le.mpr
    constructor <;> linarith [(hx i).1,(hx i).2,le_abs_self (j i:ℝ),neg_abs_le (j i:ℝ)]
  have hB := mul_le_mul_of_nonneg_left hb (by positivity : 0≤2*Real.pi*|a|)
  linarith only [hh,hB]

theorem product_envelope_summable {n : ℕ} {W : ℤ → ℝ} (hW : Summable W) (h₀ : ∀ j, 0≤W j) :
    Summable (fun j : Fin n → ℤ => ∏ i, W (j i)) := by
  let A := fun i => ENNReal.ofReal (W i)
  have hsum : (∑' i, A i) ≠ ∞ := by
    change (∑' i, ENNReal.ofReal (W i)) ≠ ∞
    rw [←ENNReal.ofReal_tsum_of_nonneg h₀ hW]; exact ENNReal.ofReal_ne_top
  have ha : (∑' j : Fin n → ℤ, ∏ i,A (j i)) ≠ ∞ := by
    rw [tsum_tensor_weights n (fun _ j => A j)]
    simpa using! (ENNReal.pow_lt_top (n:=n) hsum.lt_top).ne
  simpa only [A,ENNReal.toReal_prod,ENNReal.toReal_ofReal (h₀ _)] using! ENNReal.summable_toReal ha

/-- The width depends only on the envelope, dimension, cell mass bound and requested tolerance. -/
theorem uniform_taper_cell_error {n : ℕ} {D : (Fin n → ℤ) → ℝ}
    (hD : Summable D) (hD₀ : ∀ j, 0≤D j) {B ε : ℝ} (hB : 0≤B) (he : 0<ε) :
    ∀ᶠ a : ℝ in 𝓝 0, ∀ (μ : Measure (Coordinates n)) (g : Coordinates n → ℝ),
      (∀ j, μ (unitCube j) ≤ ENNReal.ofReal B) →
      (∀ j x, x∈unitCube j → |g x|≤D j) →
      |∫ x, g x*(1-coordinateTaper a x) ∂μ| < ε := by
  let T (a : ℝ) (j : Fin n → ℤ) := D j*min 1 (2*Real.pi*|a| * cubeRadius j)
  have hr (j : Fin n → ℤ) : 0≤cubeRadius j := by unfold cubeRadius; positivity
  have hT (a : ℝ) (j : Fin n → ℤ) : 0≤T a j := mul_nonneg (hD₀ j) (le_min zero_le_one (mul_nonneg (by positivity) (hr j)))
  have hb (a : ℝ) (j : Fin n → ℤ) : T a j ≤ D j := mul_le_of_le_one_right (hD₀ j) (min_le_left _ _)
  have hs (a : ℝ) : Summable (T a) := Summable.of_nonneg_of_le (hT a) (hb a) hD
  have ht : Tendsto (fun a => ∑' j, T a j) (𝓝 0) (𝓝 0) := by
    have hh : Tendsto (fun a => ∑' j, T a j) (𝓝 0) (𝓝 (∑' _j : Fin n → ℤ,(0:ℝ))) := by
      apply tendsto_tsum_of_dominated_convergence hD
      · intro j
        have hA : Continuous (fun a : ℝ => T a j) := by unfold T;fun_prop
        simpa [T] using! hA.tendsto 0
      · exact Eventually.of_forall (fun a j => by rw [Real.norm_of_nonneg (hT a j)];exact hb a j)
    simpa using! hh
  have hl : Tendsto (fun a => (∑' j, T a j)*B) (𝓝 0) (𝓝 0) := by simpa using! ht.mul_const B
  filter_upwards [hl.eventually_lt_const he] with a ha
  intro μ g hm hg
  have hp (j : Fin n → ℤ) (x : Coordinates n) (hx : x∈unitCube j) :
      ‖g x*(1-coordinateTaper a x)‖ₑ ≤ ENNReal.ofReal (T a j) := by
    rw [←ofReal_norm_eq_enorm, Real.norm_eq_abs,abs_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul (hg j x hx) (taper_cube_error a j hx) (abs_nonneg _) (hD₀ _))
  have hh := (enorm_integral_le_lintegral_enorm (μ:=μ) (fun x => g x*(1-coordinateTaper a x))).trans
    (cube_envelope_bound hm hp)
  rw [←ENNReal.ofReal_tsum_of_nonneg (hT a) (hs a), ←ENNReal.ofReal_mul (tsum_nonneg (hT a)),
    ←ofReal_norm_eq_enorm, Real.norm_eq_abs] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (tsum_nonneg (hT a)) hB)).mp hh |>.trans_lt ha

theorem unitCube_volume {n : ℕ} (j : Fin n → ℤ) : volume (unitCube j)=1 := by
  have H := volume_pi_pi (fun i : Fin n => Ico (j i:ℝ) (j i+1))
  change volume (Set.pi Set.univ _) = _ at H
  have he : unitCube j = Set.pi univ (fun i : Fin n => Ico (j i:ℝ) (j i+1)) := by ext x;simp [unitCube,Set.mem_pi]
  simp [he,H,Real.volume_Ico]

#print axioms uniform_taper_cell_error
#print axioms unitCube_volume
end Work2.W8
