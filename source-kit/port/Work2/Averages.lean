module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Work2.SineFourier
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Variance

@[expose] public section

/-!
# Label diagonals in the second moment of the ordered-pair statistic

Manuscript v0.9.2, Lemma 2. The inputs here are occurrence labels. No
condition is imposed on the map from labels to spatial positions.
-/

namespace Work2

/-- An ordered pair of ordered edges, with distinct labels within each edge. -/
structure PairOfEdges (L : Type*) where
  a : L
  b : L
  c : L
  d : L
  ab : a ≠ b
  cd : c ≠ d

/-- One four-label case, four three-label cases, and two two-label cases.
The labels of a case are listed in their order of first appearance. -/
inductive EdgeDiagonal (L : Type*)
  | disjoint (x y z t : L) (xy : x ≠ y) (xz : x ≠ z) (xt : x ≠ t)
      (yz : y ≠ z) (yt : y ≠ t) (zt : z ≠ t)
  | sameStarts (x y z : L) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
  | startEnd (x y z : L) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
  | endStart (x y z : L) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
  | sameEnds (x y z : L) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
  | parallel (x y : L) (xy : x ≠ y)
  | reversed (x y : L) (xy : x ≠ y)

def EdgeDiagonal.toEdges {L : Type*} : EdgeDiagonal L → PairOfEdges L
  | .disjoint x y z t xy _ _ _ _ zt => ⟨x,y,z,t,xy,zt⟩
  | .sameStarts x y z xy xz _ => ⟨x,y,x,z,xy,xz⟩
  | .startEnd x y z xy xz _ => ⟨x,y,z,x,xy,Ne.symm xz⟩
  | .endStart x y z xy _ yz => ⟨x,y,y,z,xy,yz⟩
  | .sameEnds x y z xy _ yz => ⟨x,y,z,y,xy,Ne.symm yz⟩
  | .parallel x y xy => ⟨x,y,x,y,xy,xy⟩
  | .reversed x y xy => ⟨x,y,y,x,xy,Ne.symm xy⟩

noncomputable def PairOfEdges.classify {L : Type*} (e : PairOfEdges L) : EdgeDiagonal L := by
  classical
  exact if h₁ : e.a = e.c then
    if h₂ : e.b = e.d then .parallel e.a e.b e.ab
    else .sameStarts e.a e.b e.d e.ab (h₁.symm ▸ e.cd) h₂
  else if h₃ : e.a = e.d then
    if h₄ : e.b = e.c then .reversed e.a e.b e.ab
    else .startEnd e.a e.b e.c e.ab h₁ h₄
  else if h₄ : e.b = e.c then
    .endStart e.a e.b e.d e.ab h₃ (h₄.symm ▸ e.cd)
  else if h₂ : e.b = e.d then .sameEnds e.a e.b e.c e.ab h₁ h₄
  else .disjoint e.a e.b e.c e.d e.ab h₁ h₃ h₄ h₂ e.cd

/-- The classification is a bijection even when two different occurrence
labels have identical spatial positions. -/
noncomputable def pairOfEdgesEquiv (L : Type*) : PairOfEdges L ≃ EdgeDiagonal L where
  toFun := PairOfEdges.classify
  invFun := EdgeDiagonal.toEdges
  left_inv := by
    rintro ⟨a,b,c,d,hab,hcd⟩
    classical
    simp only [PairOfEdges.classify]
    split_ifs <;> simp_all [EdgeDiagonal.toEdges]
  right_inv := by
    intro d
    classical
    cases d <;> simp_all [EdgeDiagonal.toEdges, PairOfEdges.classify, ne_comm]


/-- Embedding of two coordinate slots into arbitrary distinct occurrence labels. -/
def twoLabelEmbedding {L : Type*} (x y : L) (h : x ≠ y) : Fin 2 ↪ L where
  toFun := ![x,y]
  inj' := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp_all [ne_comm]

def edgesAsEmbeddings (L : Type*) : PairOfEdges L ≃ ((Fin 2 ↪ L) × (Fin 2 ↪ L)) where
  toFun e := (twoLabelEmbedding e.a e.b e.ab, twoLabelEmbedding e.c e.d e.cd)
  invFun e := ⟨e.1 0, e.1 1, e.2 0, e.2 1, e.1.injective.ne (by decide),
    e.2.injective.ne (by decide)⟩
  left_inv _ := rfl
  right_inv e := by
    rcases e with ⟨h,k⟩
    apply Prod.ext <;> apply DFunLike.ext <;> intro i <;> fin_cases i <;> rfl

/-- Squaring an absolutely summable ordered-pair statistic splits the sum
exactly along the seven occurrence diagonals. The input uses the same
injections of Fin 2 used by the process-level factorial sum. -/
theorem pair_statistic_sq_labels {L : Type*} (F : (Fin 2 ↪ L) → ℝ)
    (h : Summable (fun e => ‖F e‖)) :
    (∑' e, F e)^2 = ∑' d : EdgeDiagonal L,
      F ((edgesAsEmbeddings L) d.toEdges).1 * F ((edgesAsEmbeddings L) d.toEdges).2 := by
  rw [sq, tsum_mul_tsum_of_summable_norm h h]
  exact (((pairOfEdgesEquiv L).symm.trans (edgesAsEmbeddings L)).tsum_eq
    (fun e => F e.1 * F e.2)).symm

/-- The pushforward frequency under identification of labels sums all
frequencies in one block. Its ℓ¹ norm is bounded by the initial ℓ¹ norm. -/
theorem identification_frequency_contracts {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] (block : I → J) (ξ : I → ℝ) :
    ∑ j, |∑ i, if block i = j then ξ i else 0| ≤ ∑ i, |ξ i| := by
  calc
    _ ≤ ∑ j, ∑ i, |if block i = j then ξ i else 0| :=
      Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |ξ i| := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp [apply_ite]

theorem identification_preserves_strict_band {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] (block : I → J) (ξ : I → ℝ) (h : ∑ i, |ξ i| < 2) :
    ∑ j, |∑ i, if block i = j then ξ i else 0| < 2 :=
  lt_of_le_of_lt (identification_frequency_contracts block ξ) h

/-- The spatial diagonal map copying coordinates in the same label block. -/
noncomputable def labelDiagonal {I J : Type*} [Fintype I] [Fintype J] (block : I → J) :
    (J → ℝ) →L[ℝ] (I → ℝ) :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) (block i))

theorem labelDiagonal_antilipschitz {I J : Type*} [Fintype I] [Fintype J] (block : I → J)
    (onto : Function.Surjective block) : AntilipschitzWith 1 (labelDiagonal block) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  rw [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro j
  obtain ⟨i, rfl⟩ := onto j
  exact (dist_pi_le_iff dist_nonneg).mp (le_refl (dist (labelDiagonal block x) (labelDiagonal block y))) i

/-- Restriction to an actual identification diagonal as a Schwartz map. -/
noncomputable def restrictLabels {I J : Type*} [Fintype I] [Fintype J] (block : I → J)
    (onto : Function.Surjective block) (F : SchwartzMap (I → ℝ) ℂ) : SchwartzMap (J → ℝ) ℂ :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (labelDiagonal block).hasTemperateGrowth
    (labelDiagonal_antilipschitz block onto) F

theorem restrictLabels_apply {I J : Type*} [Fintype I] [Fintype J] (block : I → J)
    (onto : Function.Surjective block) (F : SchwartzMap (I → ℝ) ℂ) (x : J → ℝ) :
    restrictLabels block onto F x = F (fun i => x (block i)) := rfl

/-- Adjoint identity for the bilinear Fourier phase in manuscript convention. -/
theorem labelDiagonal_pairing {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (block : I → J) (x : J → ℝ) (ξ : I → ℝ) :
    ∑ j, x j * (∑ i, if block i = j then ξ i else 0) = ∑ i, x (block i) * ξ i := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_ite]

/-- The image of any compact strict Fourier support by block summation
is compact and stays in the open band. The Fourier trace identity identifying
this image as a bound on the actual transform is a separate analytic step. -/
theorem labelFrequencyImage_compact_strict {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] (block : I → J) {K : Set (I → ℝ)} (hK : IsCompact K)
    (hband : ∀ ξ ∈ K, ∑ i, |ξ i| < 2) :
    IsCompact ((fun (ξ : I → ℝ) j => ∑ i, if block i = j then ξ i else 0) '' K) ∧
      ∀ η ∈ ((fun (ξ : I → ℝ) j => ∑ i, if block i = j then ξ i else 0) '' K),
        ∑ j, |η j| < 2 := by
  constructor
  · apply hK.image
    refine continuous_pi fun j => continuous_finsetSum _ fun i _ => ?_
    by_cases hi : block i = j
    · simpa [hi] using (continuous_apply i : Continuous (fun ξ : I → ℝ => ξ i))
    · simp only [if_neg hi]
      exact continuous_const
  · rintro _ ⟨ξ, hξ, rfl⟩
    exact identification_preserves_strict_band block ξ (hband ξ hξ)

open MeasureTheory Filter
open scoped Topology

/-- Decay of the manuscript's normalized sinc at positive infinity. -/
theorem sineKernel_tendsto_atTop : Tendsto sineKernel atTop (𝓝 0) :=
  tendsto_sineKernel_of_abs_atTop tendsto_abs_atTop_atTop

theorem sineKernel_tendsto_atBot : Tendsto sineKernel atBot (𝓝 0) :=
  tendsto_sineKernel_of_abs_atTop tendsto_abs_atBot_atTop

/-- Sine Gram matrix; its determinant is the factorial density. -/
noncomputable def sineGram {I : Type*} (x : I → ℝ) : Matrix I I ℝ :=
  fun i j => sineKernel (x i - x j)

/-- The pointwise determinant factorization used before dominated convergence
in Lemma 2. Taking both index types to be Fin 2 gives the four-point limit. -/
theorem sineGram_cluster {I J T : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (u : I → ℝ) (v : J → ℝ) {R : T → ℝ} {l : Filter T}
    (hr : Tendsto R l atTop ∨ Tendsto R l atBot) :
    Tendsto (fun t => (sineGram (Sum.elim u (fun j => R t + v j))).det) l
      (𝓝 ((sineGram u).det * (sineGram v).det)) := by
  have hc (c : ℝ) : Tendsto (fun t => sineKernel (R t + c)) l (𝓝 0) := by
    rcases hr with ht | ht
    · exact sineKernel_tendsto_atTop.comp (tendsto_atTop_add_const_right _ _ ht)
    · exact sineKernel_tendsto_atBot.comp (tendsto_atBot_add_const_right _ _ ht)
  let A := Matrix.fromBlocks (sineGram u) (0 : Matrix I J ℝ) (0 : Matrix J I ℝ) (sineGram v)
  have hm : Tendsto (fun t => sineGram (Sum.elim u (fun j => R t + v j))) l (𝓝 A) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    cases i <;> cases j
    · exact tendsto_const_nhds
    · rename_i i j
      change Tendsto (fun t => sineKernel (u i - (R t + v j))) l (𝓝 0)
      simp_rw [show ∀ t, u i - (R t + v j) = -(R t + (v j - u i)) by intro t; ring,
        sineKernel_neg]
      exact hc _
    · rename_i i j
      change Tendsto (fun t => sineKernel (R t + v i - u j)) l (𝓝 0)
      simpa only [add_sub_assoc] using hc (v i - u j)
    · rename_i i j
      change Tendsto (fun t => sineKernel ((R t + v i) - (R t + v j))) l
        (𝓝 (sineKernel (v i - v j)))
      simpa only [add_sub_add_left_eq_sub] using
        (tendsto_const_nhds : Tendsto (fun _ : T => sineKernel (v i - v j)) l _)
  have hd : Tendsto (fun t => (sineGram (Sum.elim u (fun j => R t + v j))).det) l
      (𝓝 A.det) := (continuous_id.matrix_det.tendsto A).comp hm
  simpa only [A, Matrix.det_fromBlocks_zero₂₁] using hd

/-- Conditioning a convergent L² statistic on an event of positive mass
preserves its limiting mean when the L² limit is a deterministic constant.
Applications include both the pair average and the even-window density. -/
theorem conditional_mean_of_L2_limit {Ω T : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {E : Set Ω} (hE : MeasurableSet E)
    (hpos : 0 < μ.real E) {l : Filter T} {X : T → Lp ℝ 2 μ} {m : ℝ}
    (h : Tendsto X l (𝓝 (Lp.const 2 μ m))) :
    Tendsto (fun t => (∫ x in E, X t x ∂μ) / μ.real E) l (𝓝 m) := by
  have hfin := measure_ne_top μ E
  have hi : Tendsto (fun t => (∫ x in E, X t x ∂μ)) l
      (𝓝 (∫ x in E, (Lp.const 2 μ m) x ∂μ)) := by
    have hx := (tendsto_const_nhds (x := indicatorConstLp 2 hE hfin (1 : ℝ))).inner
      (𝕜 := ℝ) h
    simpa only [L2.inner_indicatorConstLp_one] using hx
  have hc : (∫ x in E, (Lp.const 2 μ m) x ∂μ) = μ.real E * m := by
    calc
      _ = ∫ _ in E, m ∂μ := integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_const 2 μ m))
      _ = μ.real E * m := by rw [setIntegral_const, smul_eq_mul]
  simpa only [hc, mul_div_cancel_left₀ _ hpos.ne'] using hi.div_const (μ.real E)

/-- An event on which every statistic is zero is null when the L² limit is
one. Use this with the even-window average on the empty-configuration event. -/
theorem null_event_of_zero_averages {Ω T : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {E : Set Ω} (hE : MeasurableSet E)
    {l : Filter T} [l.NeBot] {X : T → Lp ℝ 2 μ}
    (h : Tendsto X l (𝓝 (Lp.const 2 μ 1)))
    (hz : ∀ t, ∀ᵐ x ∂μ.restrict E, X t x = 0) : μ E = 0 := by
  by_contra hnon
  have hp : 0 < μ.real E := ENNReal.toReal_pos hnon (measure_ne_top μ E)
  have ht := conditional_mean_of_L2_limit hE hp h
  have heq : ∀ t, (∫ x in E, X t x ∂μ) = 0 := by
    intro t
    simpa only [integral_zero] using integral_congr_ae (hz t)
  simp only [heq, zero_div] at ht
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds ht
  exact zero_ne_one h01


/-- A coarse uniform determinant bound suffices as a dominated-convergence
majorant. This proof uses only the pointwise sine bound and the Leibniz sum. -/
theorem abs_sineGram_det_le {I : Type*} [Fintype I] [DecidableEq I] (u : I → ℝ) :
    |(sineGram u).det| ≤ (Nat.factorial (Fintype.card I) : ℝ) := by
  simpa [AbsoluteValue.abs_apply, nsmul_eq_mul] using
    (Matrix.det_le (A := sineGram u) (abv := AbsoluteValue.abs)
      (x := (1:ℝ)) (fun i j => abs_sineKernel_le_one _))

theorem sineGram_det_measurable {I Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]
    {u : Ω → I → ℝ} (hu : ∀ i, Measurable (fun x => u x i)) :
    Measurable (fun x => (sineGram (u x)).det) := by
  have hs : Measurable sineKernel := by
    unfold sineKernel
    exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
  have hdet : Continuous (fun M : I → I → ℝ => Matrix.det M) :=
    continuous_id.matrix_det
  apply hdet.measurable.comp
  exact measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
    hs.comp ((hu i).sub (hu j))

/-- Dominated convergence for the four-distinct term, in any two finite block
sizes. The varying translations are measurable and almost surely separate
the two fixed finite clusters along the averaging filter. -/
theorem integral_sineGram_cluster {Ω I J T : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {u : Ω → I → ℝ} {v : Ω → J → ℝ} (hu : ∀ i, Measurable (fun x => u x i))
    (hv : ∀ j, Measurable (fun x => v x j)) {R : T → Ω → ℝ} (hR : ∀ t, Measurable (R t))
    {l : Filter T} [l.IsCountablyGenerated]
    (hsep : ∀ᵐ x ∂μ, Tendsto (fun t => R t x) l atTop ∨ Tendsto (fun t => R t x) l atBot)
    {g : Ω → ℝ} (hg : Integrable g μ) :
    Tendsto (fun t => ∫ x, g x * (sineGram (Sum.elim (u x) (fun j => R t x + v x j))).det ∂μ)
      l (𝓝 (∫ x, g x * ((sineGram (u x)).det * (sineGram (v x)).det) ∂μ)) := by
  let C : ℝ := Nat.factorial (Fintype.card (I ⊕ J))
  apply tendsto_integral_filter_of_dominated_convergence (fun x => |g x| * C)
  · refine Eventually.of_forall fun t => hg.1.mul (sineGram_det_measurable ?_).aestronglyMeasurable
    rintro (i | j)
    · exact hu i
    · exact (hR t).add (hv j)
  · refine Eventually.of_forall fun t => Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_sineGram_det_le _) (abs_nonneg _)
  · exact hg.abs.mul_const C
  · filter_upwards [hsep] with x hx
    exact tendsto_const_nhds.mul (sineGram_cluster (u x) (v x) hx)


/-- Coordinates of an oriented edge with its first vertex at zero. -/
def edgeLocations (u : ℝ) : Fin 2 → ℝ := fun i => if i = 0 then 0 else u

theorem twoPoint_sineGram (u : ℝ) :
    (sineGram (edgeLocations u)).det = 1 - sineKernel u ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [sineGram, edgeLocations, sq]

/-- The two Lebesgue-distributed anchor coordinates in the four-label
integral are distinct almost everywhere. The other coordinates are the
two edge displacements. -/
theorem distinct_anchors_ae :
    ∀ᵐ z : (ℝ × ℝ) × (ℝ × ℝ) ∂volume, z.2.1 ≠ z.1.1 := by
  apply (Measure.ae_prod_iff_ae_ae (p := fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.2.1 ≠ z.1.1) ?_).mpr
  · refine Eventually.of_forall fun x => Measure.quasiMeasurePreserving_fst.ae (p := (· ≠ x.1)) ?_
    rw [ae_iff]
    simp [Set.setOf_eq_eq_singleton]
  · exact (isClosed_eq (continuous_fst.comp continuous_snd)
      (continuous_fst.comp continuous_fst)).isOpen_compl.measurableSet

/-- The full four-distinct-label integral of Lemma 2 after the anchor
rescaling. Both kernels are merely integrable and the anchor has mass one.
In the manuscript the canonical order of variables is (t,s,u,v); here the
two edges are grouped as ((t,u),(s,v)). -/
theorem four_distinct_integral_limit {w f : ℝ → ℝ} (hw : Integrable w)
    (hf : Integrable f) (h₁ : (∫ t, w t) = 1) :
    Tendsto (fun L : ℝ => ∫ z : (ℝ × ℝ) × (ℝ × ℝ),
      (w z.1.1 * f z.1.2) * (w z.2.1 * f z.2.2) *
      (sineGram (Sum.elim (edgeLocations z.1.2)
        (fun j => L * (z.2.1 - z.1.1) + edgeLocations z.2.2 j))).det) atTop
      (𝓝 ((∫ u, f u * (1 - sineKernel u ^ 2)) ^ 2)) := by
  let g : (ℝ × ℝ) → ℝ := fun z => w z.1 * f z.2
  have hg : Integrable g := hw.mul_prod hf
  have hv₁ (i : Fin 2) :
      Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => edgeLocations z.1.2 i) := by
    by_cases hi : i = 0
    · simp [edgeLocations, hi]
    · simp only [edgeLocations, if_neg hi]
      fun_prop
  have hv₂ (i : Fin 2) :
      Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => edgeLocations z.2.2 i) := by
    by_cases hi : i = 0
    · simp [edgeLocations, hi]
    · simp only [edgeLocations, if_neg hi]
      fun_prop
  have hsep : ∀ᵐ z : (ℝ × ℝ) × (ℝ × ℝ) ∂volume,
      Tendsto (fun L : ℝ => L*(z.2.1-z.1.1)) atTop atTop ∨
      Tendsto (fun L : ℝ => L*(z.2.1-z.1.1)) atTop atBot := by
    filter_upwards [distinct_anchors_ae] with z hz
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr hz) with h | h
    · exact Or.inr (tendsto_id.atTop_mul_const_of_neg h)
    · exact Or.inl (tendsto_id.atTop_mul_const h)
  have main := integral_sineGram_cluster hv₁ hv₂
    (R := fun L (z : (ℝ × ℝ) × (ℝ × ℝ)) => L * (z.2.1 - z.1.1)) (fun _ => by fun_prop)
    hsep (hg.mul_prod hg)
  let k : ℝ → ℝ := fun u => f u * (1 - sineKernel u ^ 2)
  let H : (ℝ × ℝ) → ℝ := fun z => w z.1 * k z.2
  have hH : (∫ z : (ℝ × ℝ), H z) = ∫ u, k u := by
    rw [show (∫ z : (ℝ × ℝ), H z) = (∫ t, w t) * ∫ u, k u from integral_prod_mul w k, h₁, one_mul]
  have hid (z : (ℝ × ℝ) × (ℝ × ℝ)) : g z.1 * g z.2 *
      ((sineGram (edgeLocations z.1.2)).det * (sineGram (edgeLocations z.2.2)).det) =
        H z.1 * H z.2 := by simp only [twoPoint_sineGram, g, H, k]; ring
  simp only [hid] at main
  have hI : (∫ z : (ℝ × ℝ) × (ℝ × ℝ), H z.1 * H z.2) = (∫ u, k u)^2 := by
    rw [show (∫ z : (ℝ × ℝ) × (ℝ × ℝ), H z.1 * H z.2) = (∫ z, H z) * ∫ z, H z from
      integral_prod_mul H H, hH, sq]
  simpa only [hI, g, k] using main


/-- In rescaled anchor/edge coordinates, a repeated-label diagram has one
free anchor and a prefactor 1/L. This covers shared-vertex diagrams with
g(u,v)=f(u)f(v) and repeated/reversed-edge diagrams with g(u)=f(u)^2. -/
theorem shared_label_integral_limit {D I : Type*} [MeasurableSpace D] {ν : Measure D}
    [SFinite ν] [Fintype I] [DecidableEq I] {w : ℝ → ℝ} (hw : Integrable w)
    {B : ℝ} (hB : ∀ x, |w x| ≤ B) {g : D → ℝ} (hg : Integrable g ν)
    (a : ℝ → ℝ × D → ℝ) (pos : ℝ → ℝ × D → I → ℝ) :
    Tendsto (fun L : ℝ => (∫ z : ℝ × D, w z.1 * g z.2 * w (a L z) *
        (sineGram (pos L z)).det ∂(volume.prod ν)) / L) atTop (𝓝 0) := by
  let C : ℝ := Nat.factorial (Fintype.card I)
  let major : ℝ × D → ℝ := fun z => (|w z.1| * |g z.2|) * B * C
  have hmajor : Integrable major (volume.prod ν) :=
    ((hw.abs.mul_prod hg.abs).mul_const B).mul_const C
  have hbound (L : ℝ) : |∫ z : ℝ × D, w z.1 * g z.2 * w (a L z) *
        (sineGram (pos L z)).det ∂(volume.prod ν)| ≤ ∫ z, major z ∂(volume.prod ν) := by
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le hmajor
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    apply mul_le_mul _ (abs_sineGram_det_le _) (abs_nonneg _) _
    · exact mul_le_mul_of_nonneg_left (hB _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    · exact mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ((abs_nonneg (w 0)).trans (hB 0))
  exact tendsto_bdd_div_atTop_nhds_zero (Eventually.of_forall fun L => (abs_le.mp (hbound L)).1)
    (Eventually.of_forall fun L => (abs_le.mp (hbound L)).2) tendsto_id


/-- The mean and second moment used in Lemma 2 give convergence in the
actual L² space to the deterministic limiting mean. -/
theorem L2_limit_of_moments {Ω T : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {l : Filter T} (X : T → Lp ℝ 2 μ) (m : ℝ)
    (h₁ : Tendsto (fun t => ∫ x, X t x ∂μ) l (𝓝 m))
    (h₂ : Tendsto (fun t => ∫ x, (X t x)^2 ∂μ) l (𝓝 (m^2))) :
    Tendsto X l (𝓝 (Lp.const 2 μ m)) := by
  let Y := Lp.const 2 μ m
  have hn (Z : Lp ℝ 2 μ) : ‖Z‖^2 = ∫ x, (Z x)^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp [sq]
  have hY : ∀ᵐ x ∂μ, Y x = m := Lp.coeFn_const 2 μ m
  have hm (t : T) : ‖X t - Y‖^2 = (∫ x, (X t x)^2 ∂μ) -
        (2*m) * (∫ x, X t x ∂μ) + m^2 := by
    rw [norm_sub_sq_real, hn, hn, L2.inner_def]
    have hcross : (∫ x, inner (𝕜 := ℝ) (X t x) (Y x) ∂μ) = m * ∫ x, X t x ∂μ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (hY.mono fun x hx => by simp [hx])
    have hYY : (∫ x, (Y x)^2 ∂μ) = m^2 := by
      calc
        _ = ∫ _x, m^2 ∂μ := integral_congr_ae (hY.mono fun _ hx => by rw [hx])
        _ = _ := by simp
    rw [hcross, hYY]
    ring
  have hz : Tendsto (fun t => ‖X t - Y‖ ^ 2) l (𝓝 0) := by
    simp_rw [hm]
    convert (h₂.sub (h₁.const_mul (2*m))).add_const (m^2) using 2
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hz

/-- Section 5's conditional factorial moment: when the mean is one, the
expected number of ordered same-site distinct pairs equals the variance. -/
theorem factorial_mean_eq_variance {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] (N : Ω → ℕ) (h₂ : MemLp (fun x => (N x : ℝ)) 2 ν)
    (h₁ : (∫ x, (N x : ℝ) ∂ν) = 1) :
    (∫ x, (falling2 (N x) : ℝ) ∂ν) = ProbabilityTheory.variance (fun x => (N x : ℝ)) ν := by
  have hf (n : ℕ) : (falling2 n : ℝ) = (n : ℝ)^2 - n := by
    cases n with
    | zero => simp [falling2]
    | succ n => simp [falling2]; ring
  simp_rw [hf]
  rw [integral_sub h₂.integrable_sq (h₂.integrable one_le_two),
    ProbabilityTheory.variance_eq_sub h₂]
  simp only [Pi.pow_apply, h₁, one_pow]

/-- For positive P(E₀), the global collision coefficient is twice the
event mass times the conditional variance. Confinement, unit conditional
mean and the identification of that variance are separate inputs. -/
theorem collision_from_conditional_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {E : Set Ω} (hE : μ E ≠ 0)
    (N : Ω → ℕ) (hoff : ∀ᵐ x ∂μ, x ∉ E → N x ≤ 1)
    (h₂ : MemLp (fun x => (N x : ℝ)) 2 (ProbabilityTheory.cond μ E))
    (h₁ : (∫ x, (N x : ℝ) ∂(ProbabilityTheory.cond μ E)) = 1) :
    2 * (∫ x, (falling2 (N x) : ℝ) ∂μ) =
      2 * μ.real E * ProbabilityTheory.variance (fun x => (N x : ℝ)) (ProbabilityTheory.cond μ E) := by
  letI := ProbabilityTheory.cond_isProbabilityMeasure_of_finite hE (measure_ne_top μ E)
  rw [← factorial_mean_eq_variance N h₂ h₁, ProbabilityTheory.cond, integral_smul_measure,
    ENNReal.toReal_inv, smul_eq_mul]
  have hz : ∀ᵐ x ∂μ, x ∉ E → (falling2 (N x) : ℝ) = 0 := by
    filter_upwards [hoff] with x hx hxe
    have hn : N x = 0 ∨ N x = 1 := by have := hx hxe; omega
    rcases hn with hn | hn <;> simp [hn, falling2]
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero hz]
  have hp : μ.real E ≠ 0 := (ENNReal.toReal_pos hE (measure_ne_top μ E)).ne'
  change 2 * _ = 2 * μ.real E * ((μ.real E)⁻¹ * _)
  field_simp <;> ring

end Work2

#print axioms Work2.pairOfEdgesEquiv
#print axioms Work2.identification_frequency_contracts
#print axioms Work2.identification_preserves_strict_band
#print axioms Work2.sineKernel_tendsto_atTop
#print axioms Work2.sineKernel_tendsto_atBot
#print axioms Work2.sineGram_cluster
#print axioms Work2.conditional_mean_of_L2_limit
#print axioms Work2.null_event_of_zero_averages

#print axioms Work2.factorial_mean_eq_variance
#print axioms Work2.collision_from_conditional_variance

#print axioms Work2.abs_sineGram_det_le
#print axioms Work2.sineGram_det_measurable
#print axioms Work2.integral_sineGram_cluster

#print axioms Work2.twoPoint_sineGram
#print axioms Work2.distinct_anchors_ae
#print axioms Work2.four_distinct_integral_limit

#print axioms Work2.edgesAsEmbeddings
#print axioms Work2.pair_statistic_sq_labels

#print axioms Work2.shared_label_integral_limit

#print axioms Work2.L2_limit_of_moments

#print axioms Work2.labelDiagonal_antilipschitz
#print axioms Work2.restrictLabels_apply
#print axioms Work2.labelDiagonal_pairing
#print axioms Work2.labelFrequencyImage_compact_strict
