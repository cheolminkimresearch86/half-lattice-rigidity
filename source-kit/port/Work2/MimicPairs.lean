module

public import Work2.Sharpness
public import Work2.Spectrum
public import Work2.Pair
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! Two-site marginals of the independent fair-coin field underlying Proposition 1. -/
noncomputable section
open MeasureTheory Set
namespace Work2.Sharpness
abbrev bitLaw := (Work2.Sharpness.uniformPMF (Fin 2)).toMeasure

private def bitPair (i j : ℤ) (u : Coins) := (u i, u j)

private theorem cylinder_two (i j : ℤ) (hi : i ≠ j) (a b : Fin 2) :
    fairCoins {u | u i = a ∧ u j = b} = bitLaw {a} * bitLaw {b} := by
  let t (k : ℤ) : Set (Fin 2) := if k=i then {a} else {b}
  have h : {u : Coins | u i = a ∧ u j = b} = Set.pi (↑({i,j} : Finset ℤ)) t := by
    ext u
    simp [Set.pi, t, hi.symm]
  rw [h, fairCoins, Measure.infinitePi_pi]
  · simp only [Finset.prod_insert (by simpa using hi : i ∉ ({j} : Finset ℤ)),
      Finset.prod_singleton, t, if_true, if_neg hi.symm, bitLaw]
  · exact fun k _ => (Set.to_countable _).measurableSet

theorem fairCoins_pair (i j : ℤ) (hi : i ≠ j) :
    fairCoins.map (fun u => (u i,u j)) = bitLaw.prod bitLaw := by
  apply Measure.ext_of_singleton
  rintro ⟨a,b⟩
  rw [Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    (measurableSet_singleton _), ← Set.singleton_prod_singleton, Measure.prod_prod]
  exact cylinder_two i j hi a b

private theorem bit_marginal (i : ℤ) : fairCoins.map (fun u => u i) = bitLaw := by
  apply Measure.ext_of_singleton
  intro b
  have h : {u : Coins | u i = b} = Set.pi (↑({i} : Finset ℤ)) (fun _ => {b}) := by
    ext u
    simp [Set.pi]
  rw [Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton b)]
  change fairCoins {u | u i = b} = _
  rw [h, fairCoins, Measure.infinitePi_pi]
  · simp [bitLaw]
  · exact fun _ _ => measurableSet_singleton b

private theorem uniform_bit_integral (g : Fin 2 → ℝ) :
    (∫ a, g a ∂bitLaw) = (g 0 + g 1)/2 := by
  rw [integral_fintype Integrable.of_finite]
  norm_num [Fin.sum_univ_two, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    Work2.Sharpness.uniformPMF_apply, smul_eq_mul]
  ring

/-- Centered coin coordinates are orthogonal, including the exact unit diagonal. -/
def sign (b : Fin 2) : ℝ := if b=0 then 1 else -1

theorem signs_mean (i : ℤ) : (∫ u, sign (u i) ∂fairCoins) = 0 := by
  rw [← integral_map (measurable_pi_apply i).aemeasurable (measurable_of_countable sign).aestronglyMeasurable,
    bit_marginal, uniform_bit_integral]
  norm_num [sign, show (1:Fin 2) ≠ 0 by decide]

theorem signs_cov (i j : ℤ) :
    (∫ u, sign (u i) * sign (u j) ∂fairCoins) = if i=j then 1 else 0 := by
  by_cases h : i=j
  · subst j
    have hh (u : Coins) : sign (u i) * sign (u i) = 1 := by
      simp [sign]; split_ifs <;> norm_num
    simp [hh]
  · let g (p : Fin 2 × Fin 2) := sign p.1 * sign p.2
    change (∫ u, g (u i, u j) ∂fairCoins) = _
    rw [← integral_map ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable
      (measurable_of_countable g).aestronglyMeasurable, fairCoins_pair i j h, if_neg h]
    change (∫ t : Fin 2 × Fin 2, sign t.1 * sign t.2 ∂bitLaw.prod bitLaw) = _
    rw [integral_prod_mul, uniform_bit_integral]
    norm_num [sign, show (1:Fin 2) ≠ 0 by decide]


def parity (t : ℤ) : ℝ := if t % 2 = 0 then 1 else -1

def coinIndex (c : Component) (t : ℤ) : ℤ :=
  match c with
  | .inl _ => t/4
  | .inr n => if t%2=0 then t/2 else (t-(2*n+1))/2

def offset (c : Component) (t : ℤ) : ℝ :=
  match c with
  | .inl i => if i=1 then 0 else parity t/2
  | .inr _ => 0

def noise (c : Component) (t : ℤ) : ℝ :=
  match c with
  | .inl i =>
    if i=0 then if t%2=0 then if t%4=0 then 1 else -1 else 0
    else if i=1 then parity t/2 else 0
  | .inr _ => parity t/2

/-- At a fixed phase the centered site value is an affine function of one fair sign. -/
theorem centered_site (c : Component) (p : Fin 4) (j : ℤ) (u : Coins) :
    (readSite c p j u : ℝ) - 1/2 =
      offset c (j-p.val) + noise c (j-p.val) * sign (u (coinIndex c (j-p.val))) := by
  generalize ht : j-(p.val:ℤ) = t
  unfold readSite
  dsimp only
  rw [ht]
  have h : t%4 = 0 ∨ t%4 = 1 ∨ t%4 = 2 ∨ t%4 = 3 := by omega
  rcases h with h|h|h|h <;>
    have hh : t%2=0 ∨ t%2=1 := by omega
  all_goals rcases hh with hh|hh <;> try omega
  all_goals cases c with
    | inl i =>
      fin_cases i <;> generalize he : u (t / 4) = b <;> fin_cases b <;>
        norm_num [offset,noise,parity,coinIndex,sign,h,hh,he] <;> decide
    | inr n =>
      simp [offset,noise,parity,coinIndex,hh,sign] <;> push_cast
      all_goals split_ifs <;> norm_num at * <;> omega

private theorem abs_sign (b : Fin 2) : |sign b| = 1 := by simp [sign]; split_ifs <;> norm_num

private theorem integrable_sign (i : ℤ) : Integrable (fun u : Coins => sign (u i)) fairCoins :=
  (integrable_const (μ := fairCoins) (1 : ℝ)).mono'
    (((measurable_of_countable sign).comp (measurable_pi_apply i)).aestronglyMeasurable)
    (.of_forall (fun u => by simp [abs_sign]))

private theorem integrable_signs (i j : ℤ) :
    Integrable (fun u : Coins => sign (u i) * sign (u j)) fairCoins :=
  (integrable_const (μ := fairCoins) (1 : ℝ)).mono'
    ((((measurable_of_countable sign).comp (measurable_pi_apply i)).mul
      ((measurable_of_countable sign).comp (measurable_pi_apply j))).aestronglyMeasurable)
    (.of_forall (fun u => by simp [abs_mul,abs_sign]))

private theorem product_affine (a b c d : ℝ) (i j : ℤ) :
    (∫ u, (a + b*sign (u i)) * (c + d*sign (u j)) ∂fairCoins) =
      a*c + (if i=j then b*d else 0) := by
  have h (u : Coins) : (a + b*sign (u i)) * (c + d*sign (u j)) =
    (a*c + a*d*sign (u j)) + c*b*sign (u i) + b*d*(sign (u i)*sign (u j)) := by ring
  simp_rw [h]
  have h₁ := (integrable_const (μ:=fairCoins) (a*c)).add ((integrable_sign j).const_mul (a*d))
  have h₂ := ((integrable_sign i).const_mul (c*b))
  have h₃ := ((integrable_signs i j).const_mul (b*d))
  have hadd := h₁.add h₂
  change Integrable (fun u : Coins => a*c+a*d*sign (u j)) fairCoins at h₁
  change Integrable (fun u : Coins => a*c+a*d*sign (u j)+c*b*sign (u i)) fairCoins at hadd
  rw [integral_add hadd h₃, integral_add h₁ h₂,
    integral_add (integrable_const _) ((integrable_sign j).const_mul _)]
  simp_rw [integral_const_mul, signs_mean, signs_cov]
  split_ifs <;> simp

def fixedPair (c : Component) (p : Fin 4) (j : ℤ) : ℝ :=
  let t := -(p.val:ℤ)
  let s := j-p.val
  offset c t * offset c s + if coinIndex c t = coinIndex c s then noise c t * noise c s else 0

theorem centered_product_fixed (c : Component) (p : Fin 4) (j : ℤ) :
    (∫ u, ((readSite c p 0 u : ℝ)-1/2) * ((readSite c p j u : ℝ)-1/2) ∂fairCoins) =
      fixedPair c p j := by
  simp_rw [centered_site, zero_sub, product_affine, fixedPair]

#print axioms fairCoins_pair
#print axioms centered_product_fixed
end Work2.Sharpness
