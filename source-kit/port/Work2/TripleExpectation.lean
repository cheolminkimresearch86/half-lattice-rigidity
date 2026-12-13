module

public import Work2.MarkedAveraging
public import Work2.TripleMoments

@[expose] public section

/-! Genuine ordered occurrence triples and their anchored expectation, with the
multiplicity of every equality pattern and the signed countable rearrangements. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace Work2.Model

def tripleSites : (ℤ × ℤ) × ℤ ≃ (Fin 3 → ℤ) where
  toFun q := ![q.2,q.2+q.1.1,q.2+q.1.2]
  invFun s := ((s 1-s 0,s 2-s 0),s 0)
  left_inv q := by ext <;> simp
  right_inv s := by funext i; fin_cases i <;> simp

def tripleMark (u : ℤ × ℤ) (N : ℤ → ℕ) : ℝ := Work2.anchoredTripleCount N u.1 u.2

theorem multiplicity_triple (N : ℤ → ℕ) (i j k : ℤ) :
    patternMultiplicity N (tripleSites ((j,k),i)) =
      Work2.anchoredTripleCount (fun a => N (a+i)) j k := by
  classical
  let s := tripleSites ((j,k),i)
  have hr (x : ℤ) : x ∈ ({i,i+j,i+k}:Finset ℤ) ↔ x ∈ range s := by
    simp only [Finset.mem_insert,Finset.mem_singleton,mem_range]
    constructor
    · rintro (rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
    · rintro ⟨l,rfl⟩
      fin_cases l <;> simp [s,tripleSites]
  unfold patternMultiplicity
  change ∏ m : range s, (N m.val).descFactorial (Nat.card {l : Fin 3 // s l = m.val}) = _
  rw [← Finset.prod_subtype ({i,i+j,i+k}:Finset ℤ) hr (fun m => (N m).descFactorial (Nat.card {l : Fin 3 // s l = m}))]
  have hc (x : ℤ) : Nat.card {l : Fin 3 // s l = x} =
      (if i=x then 1 else 0) + ((if i+j=x then 1 else 0) + (if i+k=x then 1 else 0)) := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_succ, Fin.sum_univ_two]
    rfl
  simp_rw [hc]
  by_cases hj : j=0 <;> by_cases hk : k=0 <;> by_cases hjk : j=k <;>
    simp_all [Work2.anchoredTripleCount, Work2.falling2, Work2.falling3,
      Nat.descFactorial_succ, add_comm j i, add_comm k i, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] <;> simp_all [Ne.symm, Nat.mul_comm]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

theorem anchored_triple_expectation (hX : Measurable X) (hu : UnitIntensity P X)
    (hstat : Stationary P X) (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported) (h₃ : LocalMoment P X 3)
    (w : SchwartzMap ℝ ℂ) (g : ℝ × ℝ → ℂ) (F : SchwartzMap (Coordinates 3) ℂ)
    (hF : ∀ x, F x = w (x 0) * g (x 1-x 0,x 2-x 0))
    (hw : tsupport (SchwartzMap.fourierTransformCLM ℝ w) ⊆ Ioo (-2) 2)
    (hw₀ : ∫ t, w t = 1)
    (hg : Summable (fun u : ℤ × ℤ => ‖g (((u.1:ℝ)/2),((u.2:ℝ)/2))‖)) :
    (∫ ω, (X ω).factorialSum F ∂P) = ∑' u : ℤ × ℤ, g (((u.1:ℝ)/2),((u.2:ℝ)/2)) *
      (2 * ((∫ N, (Work2.anchoredTripleCount N u.1 u.2 : ℝ) ∂occupationLaw P X : ℝ) : ℂ)) := by
  have hn : Measurable (fun ω => (X ω).occupation) := Config.measurable_occupation.comp hX
  have hmeas (u : ℤ × ℤ) : Measurable (tripleMark u) := Work2.measurable_anchoredTripleCount _ _
  have hi := occupationLaw_moment hX h₃
  have hb (u : ℤ × ℤ) := Work2.anchoredTriple_mean_bound (occupationLaw P X)
    (occupationLaw_invariant hX hstat) hi u.1 u.2
  have em (u : ℤ × ℤ) : (∫ N, tripleMark u N ∂occupationLaw P X) =
      ∫ ω, tripleMark u (X ω).occupation ∂P := integral_map hn.aemeasurable (hmeas u).aestronglyMeasurable
  have hB (u : ℤ × ℤ) : Integrable (fun ω => tripleMark u (X ω).occupation) P ∧
      (∫ ω, tripleMark u (X ω).occupation ∂P) ≤ 3 * ∫ N, (N 0:ℝ)^3 ∂occupationLaw P X := by
    constructor
    · exact (Work2.integrable_anchoredTripleCount (occupationLaw P X) hi u.1 u.2).comp_aemeasurable hn.aemeasurable
    · rw [← em u]
      exact (le_abs_self _).trans (hb u)
  change _ = ∑' u : ℤ × ℤ, _ * (2 * ((∫ N, tripleMark u N ∂occupationLaw P X : ℝ) : ℂ))
  trans ∑' u : ℤ × ℤ, g ((u.1:ℝ)/2,(u.2:ℝ)/2) * (2 * ((∫ ω, tripleMark u (X ω).occupation ∂P : ℝ) : ℂ))
  swap
  · exact tsum_congr fun u => by rw [em u]
  apply expectation_marked hX hstat hl w hw hw₀ (fun u : ℤ × ℤ => g ((u.1:ℝ)/2,(u.2:ℝ)/2))
    hg tripleMark hmeas (fun _ _ => Nat.cast_nonneg _) hB
  filter_upwards [ae_hasSum_patternTerms hX hu hl F] with ω hs
  have h := tripleSites.hasSum_iff.mpr hs
  convert h using 1
  funext q
  change _ = patternTerm F (tripleSites q) (X ω)
  unfold patternTerm
  rw [multiplicity_triple,hF]
  change _ = _ • (w ((X ω).phase+(q.2:ℝ)/2) *
    g (((X ω).phase+((q.2+q.1.1:ℤ):ℝ)/2)-((X ω).phase+(q.2:ℝ)/2),
       ((X ω).phase+((q.2+q.1.2:ℤ):ℝ)/2)-((X ω).phase+(q.2:ℝ)/2)))
  have eq (a b : ℤ) : (X ω).phase + ((a+b:ℤ):ℝ)/2 - ((X ω).phase+(a:ℝ)/2) = (b:ℝ)/2 := by
    push_cast
    ring
  rw [eq,eq,nsmul_eq_mul]
  simp [marked, shiftEncode, tripleMark, mul_comm]

#print axioms multiplicity_triple
#print axioms anchored_triple_expectation
end Work2.Model
