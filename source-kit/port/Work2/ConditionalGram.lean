module

public import Work2.ConditionalEdge
public import Work2.ConditionalCollision
public import Work2.Spectrum
public import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section

/-! The diagonal-plus-constant Gram form for arbitrary signed even sites.
After conditioning, the pairing with an arbitrary square-integrable anchor
is controlled by that same unconditional Gram form. -/
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology
namespace Work2.Windows

theorem even_site_signed (Q : Measure (ℤ → ℕ)) (c : ℝ)
    (hs : ∀ i : ℤ, MeasurePreserving (siteShift i) Q Q)
    (hcov : PairCovarianceFormula Q c) (i j : ℤ) :
    (∫ N, siteFluctuation (2*i) N * siteFluctuation (2*j) N ∂Q) =
      (if i=j then (1/4:ℝ) else 0) + c/2 := by
  let z := max (-i) (-j)
  let a := (z+i).toNat
  let b := (z+j).toNat
  have ha : (a:ℤ)=z+i := Int.toNat_of_nonneg (by dsimp [z]; omega)
  have hb : (b:ℤ)=z+j := Int.toNat_of_nonneg (by dsimp [z]; omega)
  have hab : a=b ↔ i=j := by omega
  have h := even_site_covariance Q c hcov a b
  change (∫ N, siteFluctuation ((2*a:ℕ):ℤ) N * siteFluctuation ((2*b:ℕ):ℤ) N ∂Q) = _ at h
  rw [← occupationCov_lag Q hs] at h ⊢
  simpa [Nat.cast_mul,ha,hb,hab,show 2*(z+j)-2*(z+i)=2*j-2*i by ring] using h

theorem weighted_gram {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Y : ℤ → Ω → ℝ) (h₂ : ∀ i, MemLp (Y i) 2 μ) (d : ℝ)
    (hcov : ∀ i j, (∫ x, Y i x * Y j x ∂μ) = (if i=j then (1/4:ℝ) else 0)+d)
    (S : Finset ℤ) (a : ℤ → ℝ) :
    (∫ x, (∑ i ∈ S, a i * Y i x)^2 ∂μ) = (∑ i ∈ S, (a i)^2)/4 + d*(∑ i ∈ S, a i)^2 := by
  let G (i j : ℤ) (x : Ω) := (a i * Y i x)*(a j * Y j x)
  have hi (i j : ℤ) : Integrable (G i j) μ :=
    ((h₂ i).const_mul _).integrable_mul ((h₂ j).const_mul _)
  have hg (i j : ℤ) : (∫ x, G i j x ∂μ) = (if i=j then (a i)^2/4 else 0) + d*a i*a j := by
    have hh (x : Ω) : G i j x = (a i*a j)*(Y i x*Y j x) := by dsimp [G]; ring
    simp_rw [hh,integral_const_mul,hcov]
    by_cases h : i=j <;> simp [h] <;> ring
  simp only [sq,Finset.sum_mul_sum]
  change (∫ x, ∑ i ∈ S, ∑ j ∈ S, G i j x ∂μ) = _
  rw [integral_finsetSum S (fun i _ => integrable_finsetSum S fun j _ => hi i j)]
  simp_rw [integral_finsetSum S (fun j _ => hi _ j),hg,Finset.sum_add_distrib]
  have hr (i : ℤ) (hi : i ∈ S) : (∑ j ∈ S, if i=j then (a i)^2/4 else 0) = (a i)^2/4 := by simp [hi]
  rw [Finset.sum_congr rfl hr, Finset.sum_div]
  simp only [sq,Finset.mul_sum,mul_assoc]

theorem integral_pairing_square_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Ω → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (∫ x, u x * v x ∂μ)^2 ≤ (∫ x, (u x)^2 ∂μ) * ∫ x, (v x)^2 ∂μ := by
  have H (t : ℝ) : 0 ≤ (∫ x, (u x)^2 ∂μ)*(t*t) + (2*∫ x, u x*v x ∂μ)*t + ∫ x, (v x)^2 ∂μ := by
    have hprod : Integrable (fun x => u x*v x) μ := hu.integrable_mul hv
    have hi : Integrable (fun x => (u x)^2*(t*t)+(2*t)*(u x*v x)) μ :=
      (hu.integrable_sq.mul_const (t*t)).add (hprod.const_mul (2*t))
    have h := integral_nonneg (μ := μ) (fun x => sq_nonneg (t*u x + v x))
    have hp (x : Ω) : (t*u x + v x)^2 = (u x)^2*(t*t)+(2*t)*(u x*v x)+(v x)^2 := by ring
    simp_rw [hp] at h
    rw [integral_add hi hv.integrable_sq,integral_add (hu.integrable_sq.mul_const _) (hprod.const_mul _),
      integral_mul_const,integral_const_mul] at h
    linarith
  have h := discrim_le_zero H
  unfold discrim at h
  nlinarith

#print axioms even_site_signed
#print axioms weighted_gram
#print axioms integral_pairing_square_le
end Work2.Windows
