module

public import W15Ordinary
public import W15Occ

@[expose] public section

/-! Effective strict tensors and the arithmetic stability threshold.
The convergence specification applies to every real height beyond
the natural cutoff. No enumeration of a real-valued zero is an input
to the two numerical programs. -/
open MeasureTheory
namespace Work2.Arithmetic.CountBridge
open Work2.Model Work2.Quantitative Rate
set_option maxHeartbeats 900000

theorem effective_factorial_error (rh : RiemannHypothesis) {n : ℕ} (hn : 2≤n) (hu : n≤4)
    (q : Fin n → ℚ) (D m : ℕ) (hd : 0<D) (hm : 0<m) (hδ : band q D < 2)
    (G : SchwartzMap (Coordinates n) ℂ)
    (he : ∀ x, G x=∏ i,modulation (q i) (x i)*(Cutoffs.chi ((1/(D:ℝ))*x i):ℂ))
    {T : ℝ} (hT : (effectiveTensorModulus n q D m : ℝ) ≤ T) :
    ‖physicalTest (actual_normalizedCounting rh) G T - sineTest G‖ ≤ 1/(m:ℝ) := by
  rw [effectiveTensorModulus, ite_eq_left ⟨hn,hu,hd,hm,hδ⟩] at hT
  obtain ⟨ht,hscale⟩ := tol_spec hm
  have hord := effective_ordinary_error rh (budget_one D) hδ ht hT
  have h1 := (large_height (height_spec ht hT).1).1
  have hk : (Cutoffs.decayBudgetQ 4 (1/(D:ℚ)):ℝ) ≤ (budget D:ℝ) := by
    apply (Rat.cast_le (K:=ℝ)).mpr
    exact le_add_of_nonneg_left zero_le_one
  exact (tensor_factorial_error _ hn hu q D hd (Δ:=(band q D:ℝ)) le_rfl
    (by exact_mod_cast hδ) hk (by exact_mod_cast ht.le) h1 hord G he).trans_eq hscale

theorem effectiveTensorModulus_spec (rh : RiemannHypothesis) :
    ∀ n, 2 ≤ n → n ≤ 4 → TensorModulusSpec rh n (effectiveTensorModulus n) := by
  intro n hn hu q D m hd hm hδ G _ he T hT
  exact effective_factorial_error rh hn hu q D m hd hm hδ G he hT

theorem effectiveV0_spec (rh : RiemannHypothesis) (ε : ℚ) (he : 0<ε) :
    ∀ d : ℝ, 0<d → d<1/2 → ∀ V : ℝ, (effectiveV0 ε:ℝ) ≤ V →
      let h := actual_normalizedCounting rh
      let M := corollaryM ε
      let δ := radius M d
      (ε:ℝ)≤fullShortDensity h d V →
        M⁻¹^2≤fullDefectDensity h M δ V ∧ M⁻¹^2≤fullDefectDensity h (2*M) (δ/2) V := by
  intro d hd hd' V hV
  exact rational_corollary_from_single_rate rh d hd hd' ε he effectiveTensorModulus
    (effectiveTensorModulus_spec rh) hV

#check effectiveTensorModulus_spec
#check effectiveV0_spec
#print axioms effective_factorial_error
#print axioms effectiveTensorModulus_spec
#print axioms effectiveV0_spec
end Work2.Arithmetic.CountBridge
