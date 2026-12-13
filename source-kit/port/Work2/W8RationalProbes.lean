module

public import Work2.W8RationalParameters
public import Work2.W8AllCertificates

@[expose] public section

/-! Seventeen fixed tags and their actual absolute-coordinate Schwartz tests.
Window test bundles package the unique pointwise formula specified by each tag. -/
open MeasureTheory Set
namespace Work2.W8
open Model Quantitative Cutoffs Band

inductive WindowTag where
  | density | mean | difference | square (diagram : PairDiagram)
  deriving DecidableEq, Fintype

inductive CertificateTag where
  | intensity | cell (i : Fin 4) | triple | central | window (i : WindowTag)
  deriving DecidableEq, Fintype

def WindowTag.order : WindowTag → ℕ
  | .square d => d.arity
  | _ => 2

def CertificateTag.order : CertificateTag → ℕ
  | .intensity => 1
  | .cell i => i.val+1
  | .triple => 3
  | .central => 2
  | .window i => i.order

def certificateTags : List CertificateTag :=
  [.intensity,.triple,.central,.window .density,.window .mean,.window .difference] ++
  List.ofFn CertificateTag.cell ++
  [.disjoint,.sameStarts,.startEnd,.endStart,.sameEnds,.parallel,.reversed].map (fun d => .window (.square d))

theorem certificateTags_length : certificateTags.length=17 := by decide
theorem mem_certificateTags (i : CertificateTag) : i∈certificateTags := by
  cases i with
  | cell i => fin_cases i <;> decide
  | window i =>
    cases i with
    | square d => cases d <;> decide
    | _ => decide
  | _ => decide

noncomputable section
def windowFormula (t : ℝ) (ht : 0<t) : (i : WindowTag) → Coordinates i.order → ℝ
  | .density => densityPair (Lscale t)
  | .mean => pairKernel (innerPolynomial t ht) (Lscale t)
  | .difference => pairKernel (markDiff t ht) (Lscale t)
  | .square d => weightedDiagram d QuantWindows.v (innerPolynomial t ht) (Lscale t)

theorem windowBundle_exists {t : ℚ} (ht : 0<t) (hu : t≤1/16) (i : WindowTag) :
    ∃ F : SchwartzMap (Coordinates i.order) ℂ, StrictTest F ∧ ∀ x,
      F x = ((windowFormula t (by exact_mod_cast ht) i x : ℝ):ℂ) * ∏ j, (chi ((windowTaperQ t:ℝ)*x j):ℂ) := by
  have ht' : 0<(t:ℝ) := by exact_mod_cast ht
  have hu' : (t:ℝ)≤1/16 := by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using! (show (t:ℝ)≤((1/16:ℚ):ℝ) by exact_mod_cast hu)
  have ha : 0<(windowTaperQ t:ℝ) := by exact_mod_cast windowTaperQ_pos ht
  cases i with
  | density => exact strict_density_pair ht' hu' ha (windowTaperQ_band t)
  | mean => exact strict_pair_kernel ht' hu' ha (windowTaperQ_band t)
  | difference => exact strict_difference_pair ht' hu' ha (windowTaperQ_band t)
  | square d => exact strict_diagram d ht' hu' ha (windowTaperQ_band t)

def windowBundle {t : ℚ} (ht : 0<t) (hu : t≤1/16) (i : WindowTag) : SchwartzMap (Coordinates i.order) ℂ :=
  (windowBundle_exists ht hu i).choose

theorem windowBundle_formula {t : ℚ} (ht : 0<t) (hu : t≤1/16) (i : WindowTag) (x : Coordinates i.order) :
    windowBundle ht hu i x = ((windowFormula t (by exact_mod_cast ht) i x : ℝ):ℂ) *
      ∏ j, (chi ((windowTaperQ t:ℝ)*x j):ℂ) := (windowBundle_exists ht hu i).choose_spec.2 x

def rationalTriple (t : ℚ) : SchwartzMap (Coordinates 3) ℂ :=
  let n := tripleAccuracyIndex t
  tripleTest (tripleR n) (tripleA n) (tripleAnchorBand n) (triple_parameters_at n).2.2.2.1 (triple_parameters_at n).2.2.2.2.1

def rationalTest {t : ℚ} (ht : 0<t) (hu : t≤1/16) :
    (i : CertificateTag) → SchwartzMap (Coordinates i.order) ℂ
  | .intensity => intensityWitness
  | .cell i => cellTensor cellMajorant i.val
  | .triple => rationalTriple t
  | .central => anchoredPair (paperAnchor t (by exact_mod_cast ht)) (centralPhysical t (by exact_mod_cast ht))
  | .window i => windowBundle ht hu i

theorem rationalTest_strict {t : ℚ} (ht : 0<t) (hu : t≤1/16) (i : CertificateTag) :
    StrictTest (rationalTest ht hu i) := by
  cases i with
  | intensity => exact intensityWitness_strict
  | cell i =>
    apply strict_cellTensor _ cellMajorant_band
    have hi : (i.val:ℝ)<4 := by exact_mod_cast i.isLt
    push_cast;linarith
  | triple =>
    obtain ⟨_,hr,_,ha,hB,hm,_⟩ := triple_parameters_at (tripleAccuracyIndex t)
    exact strict_tripleTest (by linarith) ha hB hm
  | central => exact (central_prescribed.{0} (t:=(t:ℝ)) (by exact_mod_cast ht) (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using! (show (t:ℝ)≤((1/16:ℚ):ℝ) by exact_mod_cast hu))).1
  | window i => exact (windowBundle_exists ht hu i).choose_spec.1

def rationalProbe {t : ℚ} (ht : 0<t) (hu : t≤1/16) (i : CertificateTag) : StrictProbe where
  order := i.order
  positiveOrder := by cases i with
    | window i => cases i with
      | square d => cases d <;> decide
      | _ => decide
    | cell i => exact Nat.succ_pos _
    | _ => decide
  order_le_four := by cases i with
    | window i => cases i with
      | square d => cases d <;> decide
      | _ => decide
    | cell i => exact i.isLt
    | _ => decide
  test := rationalTest ht hu i
  strict := rationalTest_strict ht hu i

#print axioms rationalTest_strict
#print axioms windowBundle_formula
end
end Work2.W8
