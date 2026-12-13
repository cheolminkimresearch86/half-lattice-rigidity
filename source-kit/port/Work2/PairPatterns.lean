module

public import Work2.FactorialStatistics
public import Work2.Poisson

@[expose] public section

noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal BigOperators Topology
namespace Work2.Model

/-- Reindex a two-site pattern by signed gap and anchor. -/
def pairSites : ℤ × ℤ ≃ (Fin 2 → ℤ) where
  toFun q := ![q.2, q.2+q.1]
  invFun s := (s 1-s 0,s 0)
  left_inv q := by ext <;> simp
  right_inv s := by funext i; fin_cases i <;> simp

def distinctPairCount (N : ℤ → ℕ) (i j : ℤ) : ℕ :=
  if j = 0 then Work2.falling2 (N i) else N i * N (i+j)

theorem multiplicity_pair (N : ℤ → ℕ) (i j : ℤ) :
    patternMultiplicity N (pairSites (j,i)) = distinctPairCount N i j := by
  classical
  let s := pairSites (j,i)
  have hr (x : ℤ) : x ∈ ({i,i+j} : Finset ℤ) ↔ x ∈ range s := by
    simp only [Finset.mem_insert,Finset.mem_singleton,mem_range]
    constructor
    · rintro (rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    · rintro ⟨k,rfl⟩
      fin_cases k <;> simp [s,pairSites]
  unfold patternMultiplicity
  change ∏ k : range s, (N k.val).descFactorial (Nat.card {l : Fin 2 // s l = k.val}) = _
  rw [← Finset.prod_subtype ({i,i+j}:Finset ℤ) hr (fun k => (N k).descFactorial (Nat.card {l : Fin 2 // s l = k}))]
  have hc (x : ℤ) : Nat.card {l : Fin 2 // s l = x} =
      (if i=x then 1 else 0) + (if i+j=x then 1 else 0) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_two]
    rfl
  simp_rw [hc]
  by_cases hj : j=0
  · subst j
    simp [distinctPairCount,Work2.falling2,Nat.descFactorial_succ,Nat.mul_comm]
  · have hne : i ≠ i+j := by omega
    simp [distinctPairCount,hj,hne,hne.symm,Nat.descFactorial_succ]

/-- A summable deterministic bound for half-lattice samples, uniform over the phase. -/
theorem shifted_schwartz_envelope (w : SchwartzMap ℝ ℂ) :
    ∃ W : ℤ → ℝ, Summable W ∧ (∀ i, 0 ≤ W i) ∧
      ∀ θ ∈ Ico (0:ℝ) (1/2), ∀ i : ℤ, ‖w (θ+(i:ℝ)/2)‖ ≤ W i := by
  let v := Work2.dilateHalf w
  let K : Compacts ℝ := ⟨Icc (0:ℝ) 1, isCompact_Icc⟩
  let vc : C(ℝ, ℂ) := ⟨v, v.continuous⟩
  let W (i : ℤ) := ‖(vc.comp (ContinuousMap.addRight (i:ℝ))).restrict K‖
  refine ⟨W, ?_, fun _ => norm_nonneg _, ?_⟩
  · apply summable_of_isBigO (Real.summable_abs_int_rpow (b := 2) (by norm_num))
    apply (isBigO_norm_restrict_cocompact vc (b := 2) (by norm_num) ?_ K).comp_tendsto Int.tendsto_coe_cofinite
    simpa [Real.norm_eq_abs,vc] using v.isBigO_cocompact_rpow (-2)
  · intro θ hθ i
    have hx : 2*θ ∈ K := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have h := ContinuousMap.norm_coe_le_norm ((vc.comp (ContinuousMap.addRight (i:ℝ))).restrict K) ⟨2*θ,hx⟩
    change ‖Work2.dilateHalf w (2*θ+i)‖ ≤ W i at h
    rwa [Work2.dilateHalf_apply, show (2*θ+(i:ℝ))/2 = θ+i/2 by ring] at h

theorem summable_half_samples (f : SchwartzMap ℝ ℂ) :
    Summable (fun j : ℤ => ‖f ((j:ℝ)/2)‖) := by
  obtain ⟨W, hw, _, hb⟩ := shifted_schwartz_envelope f
  apply hw.of_norm_bounded
  intro j
  simpa using hb 0 (by constructor <;> norm_num) j

theorem hasSum_anchored_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}
    (hX : Measurable X) (hu : UnitIntensity P X) (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported)
    (w f : SchwartzMap ℝ ℂ) (F : SchwartzMap (Coordinates 2) ℂ)
    (hF : ∀ x, F x = w (x 0) * f (x 1 - x 0)) :
    ∀ᵐ ω ∂P, HasSum (fun q : ℤ × ℤ => w ((X ω).phase + (q.2:ℝ)/2) * f ((q.1:ℝ)/2) *
      ((distinctPairCount (X ω).occupation q.2 q.1 : ℕ) : ℂ)) ((X ω).factorialSum F) := by
  filter_upwards [ae_hasSum_patternTerms hX hu hl F] with ω h
  have hr := pairSites.hasSum_iff.mpr h
  convert hr using 1
  funext q
  change _ = patternTerm F (pairSites q) (X ω)
  unfold patternTerm
  rw [multiplicity_pair, hF]
  change _ = _ • (w ((X ω).phase+(q.2:ℝ)/2) * f (((X ω).phase+((q.2+q.1:ℤ):ℝ)/2)-((X ω).phase+(q.2:ℝ)/2)))
  push_cast
  rw [show (X ω).phase + ((q.2:ℝ)+q.1)/2 - ((X ω).phase + (q.2:ℝ)/2) = (q.1:ℝ)/2 by ring, nsmul_eq_mul]
  ring

#print axioms multiplicity_pair
#print axioms shifted_schwartz_envelope
#print axioms hasSum_anchored_pair
end Work2.Model
