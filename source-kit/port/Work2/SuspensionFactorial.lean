module

public import Work2.GridAnchoring
public import Work2.FactorialStatistics

@[expose] public section

/-! Absolute integration of the occurrence factorial series over the actual
suspension. Repeated spatial sites are counted by descending factorials. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Work2.Suspension
open Model Model.Config

private theorem raw_grid {n B : ℕ} (z : ℝ) (hz : z ∈ Ioo (0:ℝ) 1)
    (N : ℤ → ℕ) (hb : ∀ j, N j ≤ B) (F : SchwartzMap (Coordinates n) ℂ)
    (W : (Fin n → ℤ) → ℝ) (hw : Summable W) (hw' : ∀ s, 0 ≤ W s)
    (hf : ∀ s : Fin n → ℤ, ‖F (fun i => point z (s i))‖ ≤ W s) :
    (config z N).factorialSum F =
      ∑' s : Fin n → ℤ, (patternMultiplicity N s : ℂ) * F (fun i => point z (s i)) := by
  classical
  let C := config z N
  have hθ : z/2 ∈ Ico (0:ℝ) (1/2) := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have he (j : ℤ) : z/2 + (j:ℝ)/2 = point z j := by unfold point; ring
  have hl : C.OnHalfLattice (z/2) := by
    intro x hx
    by_contra! h
    exact hx (Function.extend_apply' N (fun _ => 0) x fun ⟨j,hj⟩ => h j ((he j).trans hj).symm)
  have ho : C.occupation = N := funext fun j => (C.occupation_eq_mult hθ hl j).trans (by rw [he]; exact config_at _ _ _)
  let A := C.occupation
  let encode (l : Fin n ↪ GridLabels A) : (Fin n → ℤ) × (Fin n → Fin B) :=
    (SitePattern A l,fun i => ⟨(l i).2.val, (l i).2.isLt.trans_le (by change C.occupation _ ≤ B; rw [ho]; exact hb _)⟩)
  have hi : Function.Injective encode := by
    intro l k hk
    apply Function.Embedding.ext
    intro i
    have hj := congrFun (congrArg Prod.fst hk) i
    have hu := congrArg Fin.val (congrFun (congrArg Prod.snd hk) i)
    exact Sigma.ext hj ((Fin.heq_ext_iff (congrArg A hj)).mpr hu)
  have hws : Summable (fun p : (Fin n → ℤ) × (Fin n → Fin B) => W p.1) := by
    simpa using hw.mul_of_nonneg ((hasSum_fintype (fun _ : Fin n → Fin B => (1:ℝ))).summable) hw' (fun _ => zero_le_one)
  let e := (Equiv.refl (Fin n)).embeddingCongr (gridEquiv C hθ hl)
  have hSum : Summable (fun l : Fin n ↪ C.Label => F (fun i => (l i).1)) := by
    apply e.summable_iff.mp
    apply Summable.of_norm_bounded (hws.comp_injective hi)
    intro l
    change ‖F (fun i => z/2 + ((l i).1:ℝ)/2)‖ ≤ W _
    simpa only [he] using hf (SitePattern A l)
  rw [factorialSum_lattice C hθ hl F hSum]
  exact tsum_congr fun s => by simp only [ho,he,nsmul_eq_mul,patternMultiplicity]

private theorem phase_ae_open : ∀ᵐ z ∂phaseLaw, z ∈ Ioo (0:ℝ) 1 := by
  change ∀ᵐ z ∂volume.restrict (Ioc (0:ℝ) 1), _
  have h₁ : ∀ᵐ z : ℝ ∂volume.restrict (Ioc (0:ℝ) 1), z ≠ 1 := ae_restrict_of_ae (by simpa [ae_iff] using (measure_singleton (μ:=volume) (1:ℝ)))
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1)),h₁] with z hz h
  exact ⟨hz.1,lt_of_le_of_ne hz.2 h⟩

theorem expectation_factorial_grid_of_envelope (Q : Measure (ℤ → ℕ)) [IsProbabilityMeasure Q]
    {B n : ℕ} (hb : ∀ᵐ N ∂Q, ∀ j, N j ≤ B) (hn : 0 < n) (F : SchwartzMap (Coordinates n) ℂ)
    (W : (Fin n → ℤ) → ℝ) (hw : Summable W) (hw' : ∀ s, 0≤W s)
    (hf : ∀ z ∈ Icc (0:ℝ) 1, ∀ s : Fin n → ℤ, ‖F (fun k=>point z (s k))‖ ≤ W s) :
    (∫ a : ℝ × (ℤ → ℕ), (config a.1 a.2).factorialSum F ∂suspendedSource Q) =
    ∑' s : Fin n → ℤ, ((∫ N, (patternMultiplicity N s : ℝ) ∂Q : ℝ):ℂ) *
      ∫ z, F (fun k => point z (s k)) ∂phaseLaw := by
  let μ := suspendedSource Q
  let m := fun (s : Fin n → ℤ) (N : ℤ → ℕ) => (patternMultiplicity N s : ℝ)
  let f := fun (s : Fin n → ℤ) (z : ℝ) => F (fun i => point z (s i))
  let T := fun s (a : ℝ × (ℤ → ℕ)) => (m s a.2 : ℂ) * f s a.1
  let K := (n * B^n : ℕ)
  have hm (s) : Measurable (m s) := (measurable_of_countable _).comp (measurable_patternMultiplicity s)
  have hc (s) : Continuous (f s) := F.continuous.comp (continuous_pi fun i => by unfold point; fun_prop)
  have hmB (s) : ∀ᵐ N ∂Q, ‖m s N‖ ≤ (K:ℝ) := by
    filter_upwards [hb] with N hN
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (patternMultiplicity_le_sum_powers hn N s).trans
      ((Finset.sum_le_sum (s:=Finset.univ) fun i _ => Nat.pow_le_pow_left (hN (s i)) n).trans_eq (by simp [K]))
  have hfB (s) : ∀ᵐ z ∂phaseLaw, ‖f s z‖ ≤ W s := phase_ae_open.mono fun z hz => hf z (Ioo_subset_Icc_self hz) s
  have hi (s) : Integrable (T s) μ :=
    (Integrable.mul_prod ((integrable_const (μ:=phaseLaw) (W s)).mono' (hc s).measurable.aestronglyMeasurable (hfB s))
      (((integrable_const (μ:=Q) (K:ℝ)).mono' (hm s).aestronglyMeasurable (hmB s)).ofReal)).congr (ae_of_all _ fun a => mul_comm _ _)
  have hB (s) : ∀ᵐ a ∂μ, ‖T s a‖ ≤ (K:ℝ)*W s := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae (hfB s),
      Measure.quasiMeasurePreserving_snd.tendsto_ae (hmB s)] with a ha hb
    exact (norm_mul _ _).le.trans (mul_le_mul (by simpa using hb) ha (norm_nonneg _) (Nat.cast_nonneg _))
  have sumNorm : Summable (fun s => ∫ a, ‖T s a‖ ∂μ) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) _ (hw.mul_left (K:ℝ))
    intro s
    simpa using integral_mono_ae (hi s).norm (integrable_const (μ:=μ) ((K:ℝ)*W s)) (hB s)
  calc
    _ = ∫ a, ∑' s, T s a ∂μ := by
      apply integral_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae phase_ae_open,
        Measure.quasiMeasurePreserving_snd.tendsto_ae hb] with a ha hN
      exact raw_grid a.1 ha a.2 hN F W hw hw' (hf _ (Ioo_subset_Icc_self ha))
    _ = ∑' s, ∫ a, T s a ∂μ := (integral_tsum_of_summable_integral_norm hi sumNorm).symm
    _ = _ := by
      apply tsum_congr
      intro s
      trans ∫ a : ℝ × (ℤ → ℕ), f s a.1 * (m s a.2 : ℂ) ∂phaseLaw.prod Q
      · exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
      · rw [integral_prod_mul (f s) (fun N => (m s N:ℂ)),integral_complex_ofReal,mul_comm]

theorem expectation_factorial_grid (Q : Measure (ℤ → ℕ)) [IsProbabilityMeasure Q]
    {B n : ℕ} (hb : ∀ᵐ N ∂Q, ∀ j, N j ≤ B) (hn : 0 < n) (F : SchwartzMap (Coordinates n) ℂ) :
    (∫ a : ℝ × (ℤ → ℕ), (config a.1 a.2).factorialSum F ∂suspendedSource Q) =
    ∑' s : Fin n → ℤ, ((∫ N, (patternMultiplicity N s : ℝ) ∂Q : ℝ):ℂ) *
      ∫ z, F (fun k => point z (s k)) ∂phaseLaw := by
  obtain ⟨W,hw,hnn,hbnd⟩ := grid_envelope F
  exact expectation_factorial_grid_of_envelope Q hb hn F W hw hnn hbnd

#print axioms expectation_factorial_grid
end Work2.Suspension
