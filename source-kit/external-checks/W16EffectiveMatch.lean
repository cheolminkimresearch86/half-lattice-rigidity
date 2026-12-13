module

public import W16EffectiveSpec
public import W16ArithmeticMatch
public import W16SafeV
public import W12ActualSigned

@[expose] public section

/-! Relate the independent, open-strip formulation to the arithmetic API.
The equivalences are uniform in a proposed rate and a proposed height. -/
open MeasureTheory Set
namespace Work2.W16.Effective
open Work2.Arithmetic Work2.Arithmetic.CountBridge Work2.Arithmetic.Weil.Native
open Work2.W16.Arith
set_option maxHeartbeats 900000

theorem measured_eq (rh : RiemannHypothesis) {n : ℕ}
    (G : SchwartzMap (Fin n → ℝ) ℂ) (T : ℝ) :
    measured G T = physicalTest (actual_normalizedCounting rh) G T := by
  unfold measured physicalTest
  rw [integral_Icc_eq_integral_Ioc]
  congr 1
  apply integral_congr_ae
  filter_upwards with s
  let e : (Fin n ↪ FullSigned) ≃ (Fin n ↪ Occurrence) :=
    Equiv.embeddingCongr (Equiv.refl _) (actualSignedEquiv rh)
  rw [← e.tsum_eq]
  unfold physicalTuple tupleSum
  apply tsum_congr
  intro a
  congr 1
  funext i
  change ((actualSignedEquiv rh (a i)).1.val.im - s) * Real.log T / (2 * Real.pi) = _
  rw [actualSignedEquiv_height]
  rfl

theorem probe_eq {n : ℕ} (q : Fin n → ℚ) (D : ℕ) (x : Fin n → ℝ) :
    probe q D x = ∏ i,modulation (q i) (x i)*(Cutoffs.chi ((1/(D:ℝ))*x i):ℂ) := by
  unfold probe
  apply Finset.prod_congr rfl
  intro i _
  rw [div_eq_mul_inv, one_div, mul_comm (x i)]
  rfl

theorem accuracy_iff (N : Rate) : Accuracy N ↔
    ∀ rh : RiemannHypothesis, ∀ n, 2 ≤ n → n ≤ 4 → TensorModulusSpec rh n (N n) := by
  constructor
  · intro P rh n hn hu q D m hd hm hb G hG hg T ht
    have h := P rh n ⟨hn,hu⟩ q D m hd hm hb T ht G hG
      (fun x => (hg x).trans (probe_eq q D x).symm)
    rw [measured_eq rh] at h
    exact h
  · intro P rh n hn q D m hd hm hb T ht G hG hg
    rw [measured_eq rh]
    exact P rh n hn.1 hn.2 q D m hd hm hb G hG
      (fun x => (hg x).trans (probe_eq q D x)) T ht

theorem uniform_iff (H : ℚ → ℕ) : Uniform H ↔
    ∀ rh : RiemannHypothesis, ∀ ε : ℚ, 0 < ε →
    ∀ d : ℝ, 0 < d → d < 1/2 → ∀ V : ℝ, (H ε:ℝ) ≤ V →
      let h := actual_normalizedCounting rh
      let M := corollaryM ε
      let δ := Quantitative.radius M d
      (ε:ℝ) ≤ fullShortDensity h d V →
        M⁻¹^2 ≤ fullDefectDensity h M δ V ∧ M⁻¹^2 ≤ fullDefectDensity h (2*M) (δ/2) V := by
  have sc (x : ℝ) : corollaryM x = max 1 ((400000000/x)^4) := by
    unfold corollaryM
    norm_num
  constructor
  · intro P rh ε he d hd hu V hv h M δ hs
    have r := P rh ε he V hv d ⟨hd,hu⟩
    simp only [short_eq,defect_eq,one_div] at r
    simpa only [M,δ,h,sc,Quantitative.radius,one_div,inv_pow] using (r hs).symm
  · intro P rh ε he V hv d hd h M r hs
    rw [short_eq] at hs
    have q := P rh ε he d hd.1 hd.2 V hv hs
    simp only [sc,Quantitative.radius,one_div] at q
    simpa only [defect_eq,M,r,h,one_div,inv_pow] using q.symm

theorem tensor_match : Accuracy effectiveTensorModulus :=
  (accuracy_iff _).mpr effectiveTensorModulus_spec
theorem tensor_safe_match : Accuracy effectiveTensorModulusSafe :=
  (accuracy_iff _).mpr effectiveTensorModulusSafe_spec
theorem height_match : Uniform effectiveV0 :=
  (uniform_iff _).mpr effectiveV0_spec
theorem height_safe_match : Uniform effectiveV0Safe :=
  (uniform_iff _).mpr effectiveV0Safe_spec

#print axioms height_safe_match
#print axioms tensor_safe_match
end Work2.W16.Effective
