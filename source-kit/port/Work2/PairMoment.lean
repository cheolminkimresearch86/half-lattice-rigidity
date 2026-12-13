module

public import Work2.SquareTest
public import Work2.FactorialSummability

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! Reindexing the second moment into actual occurrence-factorial tests. -/
noncomputable section
open MeasureTheory Set Filter
namespace Work2

inductive PairDiagram where
  | disjoint
  | sameStarts
  | startEnd
  | endStart
  | sameEnds
  | parallel
  | reversed
  deriving DecidableEq, Fintype

abbrev PairDiagram.arity : PairDiagram → ℕ
  | .disjoint => 4
  | .sameStarts => 3
  | .startEnd => 3
  | .endStart => 3
  | .sameEnds => 3
  | .parallel => 2
  | .reversed => 2

instance (d : PairDiagram) : NeZero d.arity := ⟨by cases d <;> decide⟩

def PairDiagram.slots : (d : PairDiagram) → Fin 4 → Fin d.arity
  | .disjoint => ![0,1,2,3]
  | .sameStarts => ![0,1,0,2]
  | .startEnd => ![0,1,2,0]
  | .endStart => ![0,1,1,2]
  | .sameEnds => ![0,1,2,1]
  | .parallel => ![0,1,0,1]
  | .reversed => ![0,1,1,0]

theorem PairDiagram.onto (d : PairDiagram) : Function.Surjective d.slots := by
  cases d <;> decide

def list3 {L : Type*} (x y z : L) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : Fin 3 ↪ L where
  toFun := ![x,y,z]
  inj' := by intro i j; fin_cases i <;> fin_cases j <;> simp_all [ne_comm]

def list4 {L : Type*} (x y z t : L) (hxy : x ≠ y) (hxz : x ≠ z) (hxt : x ≠ t)
    (hyz : y ≠ z) (hyt : y ≠ t) (hzt : z ≠ t) : Fin 4 ↪ L where
  toFun := ![x,y,z,t]
  inj' := by intro i j; fin_cases i <;> fin_cases j <;> simp_all [ne_comm]

def packDiagram {L : Type*} : EdgeDiagonal L → (d : PairDiagram) × (Fin d.arity ↪ L)
  | .disjoint x y z t hxy hxz hxt hyz hyt hzt => ⟨.disjoint, list4 x y z t hxy hxz hxt hyz hyt hzt⟩
  | .sameStarts x y z hxy hxz hyz => ⟨.sameStarts, list3 x y z hxy hxz hyz⟩
  | .startEnd x y z hxy hxz hyz => ⟨.startEnd, list3 x y z hxy hxz hyz⟩
  | .endStart x y z hxy hxz hyz => ⟨.endStart, list3 x y z hxy hxz hyz⟩
  | .sameEnds x y z hxy hxz hyz => ⟨.sameEnds, list3 x y z hxy hxz hyz⟩
  | .parallel x y hxy => ⟨.parallel, twoLabelEmbedding x y hxy⟩
  | .reversed x y hxy => ⟨.reversed, twoLabelEmbedding x y hxy⟩

def unpackDiagram {L : Type*} : ((d : PairDiagram) × (Fin d.arity ↪ L)) → EdgeDiagonal L
  | ⟨.disjoint,e⟩ => .disjoint (e 0) (e 1) (e 2) (e 3) (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
  | ⟨.sameStarts,e⟩ => .sameStarts (e 0) (e 1) (e 2) (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
  | ⟨.startEnd,e⟩ => .startEnd (e 0) (e 1) (e 2) (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
  | ⟨.endStart,e⟩ => .endStart (e 0) (e 1) (e 2) (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
  | ⟨.sameEnds,e⟩ => .sameEnds (e 0) (e 1) (e 2) (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
  | ⟨.parallel,e⟩ => .parallel (e 0) (e 1) (e.injective.ne (by decide))
  | ⟨.reversed,e⟩ => .reversed (e 0) (e 1) (e.injective.ne (by decide))

set_option maxHeartbeats 1200000 in
def diagramEmbeddingEquiv (L : Type*) : EdgeDiagonal L ≃ (d : PairDiagram) × (Fin d.arity ↪ L) where
  toFun := packDiagram
  invFun := unpackDiagram
  left_inv d := by cases d <;> rfl
  right_inv := by
    rintro ⟨d,e⟩
    cases d <;> apply congrArg (Sigma.mk _) <;> apply DFunLike.ext <;> intro i <;> fin_cases i <;> rfl

set_option maxHeartbeats 1200000 in
/-- Configurationwise factorial square identity with all seven individual
factorial tests. The summability premise follows a.s. from unit intensity. -/
theorem factorial_pair_square (C : Model.Config)
    (T : SchwartzMap (Model.Coordinates 2) ℂ) (Q : SchwartzMap (Model.Coordinates 4) ℂ)
    (hq : ∀ x, Q x = T ![x 0,x 1] * T ![x 2,x 3])
    (hs : Summable (fun l : Fin 2 ↪ C.Label => T (fun i => (l i).1))) :
    (C.factorialSum T)^2 =
      ∑ d : PairDiagram, C.factorialSum (restrictLabels d.slots d.onto Q) := by
  let H (l : Fin 2 ↪ C.Label) := T (fun i => (l i).1)
  let E := ((diagramEmbeddingEquiv C.Label).symm.trans
    (pairOfEdgesEquiv C.Label).symm).trans (edgesAsEmbeddings C.Label)
  let U (e : (Fin 2 ↪ C.Label) × (Fin 2 ↪ C.Label)) := H e.1 * H e.2
  have hsum : Summable U := summable_mul_of_summable_norm hs.norm hs.norm
  have hs' : Summable (fun y => U (E y)) := E.summable_iff.mpr hsum
  have hpt (d : PairDiagram) (l : Fin d.arity ↪ C.Label) :
      U (E ⟨d,l⟩) = restrictLabels d.slots d.onto Q (fun i => (l i).1) := by
    rw [restrictLabels_apply, hq]
    cases d <;> apply congrArg₂ (· * ·) <;> apply congrArg (fun p : Model.Coordinates 2 => T p) <;> funext i <;> fin_cases i <;> rfl
  calc
    _ = ∑' e, U e := by simpa only [sq] using! tsum_mul_tsum_of_summable_norm hs.norm hs.norm
    _ = ∑' y, U (E y) := (E.tsum_eq U).symm
    _ = ∑' (d : PairDiagram) (l : Fin d.arity ↪ C.Label), U (E ⟨d,l⟩) := hs'.tsum_sigma
    _ = _ := by simp_rw [hpt]; rw [tsum_fintype]; rfl

/-- Almost-sure second moment expansion, for arbitrary stationary or
nonstationary processes of unit intensity as in the model. -/
theorem ae_factorial_pair_square {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Model.Config} (hX : Measurable X) (hu : Model.UnitIntensity P X)
    (T : SchwartzMap (Model.Coordinates 2) ℂ) (Q : SchwartzMap (Model.Coordinates 4) ℂ)
    (hq : ∀ x, Q x = T ![x 0,x 1] * T ![x 2,x 3]) :
    ∀ᵐ ω ∂P, ((X ω).factorialSum T)^2 =
      ∑ d : PairDiagram, (X ω).factorialSum (restrictLabels d.slots d.onto Q) := by
  filter_upwards [Model.ae_summable_factorials hX hu] with ω hω
  exact factorial_pair_square (X ω) T Q hq (hω _ T)

theorem factorial_square_transfer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Model.Config} (hX : Measurable X) (hu : Model.UnitIntensity P X)
    (T : SchwartzMap (Model.Coordinates 2) ℂ) (Q : SchwartzMap (Model.Coordinates 4) ℂ)
    (hq : ∀ x, Q x = T ![x 0,x 1] * T ![x 2,x 3]) (hQ : Model.StrictTest Q)
    (hh : ∀ d : PairDiagram,
      Integrable (fun ω => (X ω).factorialSum (restrictLabels d.slots d.onto Q)) P)
    (h2 : Model.Matches P X 2) (h3 : Model.Matches P X 3) (h4 : Model.Matches P X 4) :
    (∫ ω, ((X ω).factorialSum T)^2 ∂P) =
      ∑ d : PairDiagram, ∫ x : Model.Coordinates d.arity,
        restrictLabels d.slots d.onto Q x * (Model.sineDensity x : ℂ) := by
  rw [integral_congr_ae (ae_factorial_pair_square hX hu T Q hq), integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro d _
    have hhmatch : Model.Matches P X d.arity := by cases d <;> assumption
    exact hhmatch _ (strictTest_restrictLabels d.slots d.onto Q hQ)
  · exact fun i _ => hh i

#print axioms Work2.PairDiagram.onto
#print axioms Work2.diagramEmbeddingEquiv
#print axioms Work2.factorial_pair_square
#print axioms Work2.ae_factorial_pair_square
#print axioms Work2.factorial_square_transfer

end Work2
