module

public import Work2.MimicPairs

@[expose] public section

/-! Centered triple moments of the sharpness construction. All integer indices
are unrestricted, including three coincident sites. -/
noncomputable section
open MeasureTheory Set
namespace Work2.Sharpness
private def flip (b : Fin 2) := Equiv.swap 0 1 b
private def flipCoins (u : Coins) : Coins := fun i => flip (u i)

private theorem flip_preserves : MeasurePreserving flip bitLaw bitLaw := by
  refine ⟨measurable_of_countable _, Measure.ext_of_singleton ?_⟩
  intro b
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton b)]
  have he : flip ⁻¹' {b} = {flip b} := by
    ext z
    change (Equiv.swap 0 1) z = b ↔ z = (Equiv.swap 0 1) b
    exact (Equiv.swap 0 1).apply_eq_iff_eq_symm_apply
  rw [he]
  simp [bitLaw,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

private theorem flipCoins_preserves : MeasurePreserving flipCoins fairCoins fairCoins := by
  have hm : Measurable flipCoins := Measurable.of_eval (fun i => flip_preserves.measurable.comp (measurable_pi_apply i))
  refine ⟨hm, Measure.eq_infinitePi _ (fun s t ht => ?_)⟩
  rw [Measure.map_apply hm (.pi s.countable_toSet (fun i _ => ht i))]
  change fairCoins (Set.pi (s:Set ℤ) (fun i => flip ⁻¹' t i)) = _
  rw [fairCoins, Measure.infinitePi_pi _ (fun i hi => flip_preserves.measurable (ht i))]
  exact Finset.prod_congr rfl fun i hi => flip_preserves.measure_preimage (ht i).nullMeasurableSet

private theorem sign_flip (b : Fin 2) : sign (flip b) = -sign b := by
  fin_cases b <;> norm_num [flip,sign,Equiv.swap_apply_def]

private def coordSign (j : ℤ) (u : Coins) := sign (u j)
private theorem meas_coordSign (j : ℤ) : Measurable (coordSign j) :=
  (measurable_of_countable sign).comp (measurable_pi_apply _)

private theorem coordSign_abs (j : ℤ) (u : Coins) : |coordSign j u| = 1 := by
  unfold coordSign sign
  split <;> norm_num

private theorem intSign (j : ℤ) : Integrable (coordSign j) fairCoins :=
  (integrable_const (μ:=fairCoins) (1:ℝ)).mono' (meas_coordSign _).aestronglyMeasurable
    (.of_forall fun u => by simp [Real.norm_eq_abs,coordSign_abs])

private theorem intSigns (i j : ℤ) : Integrable (fun u => coordSign i u*coordSign j u) fairCoins :=
  (integrable_const (μ:=fairCoins) (1:ℝ)).mono' ((meas_coordSign _).mul (meas_coordSign _)).aestronglyMeasurable
    (.of_forall fun u => by simp [Real.norm_eq_abs,abs_mul,coordSign_abs])

/-- A global flip of the independent fair coins negates every odd sign monomial. -/
theorem signs_triple (i j k : ℤ) :
    (∫ u, sign (u i)*sign (u j)*sign (u k) ∂fairCoins) = 0 := by
  let f (u : Coins) := coordSign i u * coordSign j u * coordSign k u
  have hm : Measurable f := ((meas_coordSign _).mul (meas_coordSign _)).mul (meas_coordSign _)
  have hi := integral_map flipCoins_preserves.measurable.aemeasurable (hm.aestronglyMeasurable (μ:=fairCoins.map flipCoins))
  rw [flipCoins_preserves.map_eq] at hi
  have h (u : Coins) : f (flipCoins u) = - f u := by simp [f,coordSign,flipCoins,sign_flip]
  simp_rw [h,integral_neg] at hi
  change (∫ u, f u ∂fairCoins) = 0
  linarith

private theorem intThree (i j k : ℤ) :
    Integrable (fun u => coordSign i u*coordSign j u*coordSign k u) fairCoins :=
  (integrable_const (μ:=fairCoins) (1:ℝ)).mono'
    (((meas_coordSign _).mul (meas_coordSign _)).mul (meas_coordSign _)).aestronglyMeasurable
    (.of_forall fun u => by simp [Real.norm_eq_abs,abs_mul,coordSign_abs])

private theorem affine_triple (a b c d e f : ℝ) (i j k : ℤ) :
    (∫ u, (a+b*coordSign i u)*(c+d*coordSign j u)*(e+f*coordSign k u) ∂fairCoins) =
      a*c*e + a*(if j=k then d*f else 0) + c*(if i=k then b*f else 0) +
        e*(if i=j then b*d else 0) := by
  let v := fun u => coordSign i u
  let w := fun u => coordSign j u
  let z := fun u => coordSign k u
  have hex (u : Coins) : (a+b*coordSign i u)*(c+d*coordSign j u)*(e+f*coordSign k u) =
      (((a*c*e + (b*c*e) * v u) + ((a*d*e) * w u + (a*c*f) * z u)) +
        ((a*d*f)*(w u*z u) + (b*c*f)*(v u*z u))) +
        ((b*d*e)*(v u*w u) + (b*d*f)*(v u*w u*z u)) := by dsimp only [v,w,z]; ring
  simp_rw [hex]
  have I1 := (integrable_const (μ:=fairCoins) (a*c*e)).add ((intSign i).const_mul (b*c*e))
  have I2 := ((intSign j).const_mul (a*d*e)).add ((intSign k).const_mul (a*c*f))
  have I3 := ((intSigns j k).const_mul (a*d*f)).add ((intSigns i k).const_mul (b*c*f))
  have I4 := ((intSigns i j).const_mul (b*d*e)).add ((intThree i j k).const_mul (b*d*f))
  change Integrable (fun u => a*c*e+(b*c*e)*v u) fairCoins at I1
  change Integrable (fun u => (a*d*e)*w u + (a*c*f)*z u) fairCoins at I2
  change Integrable (fun u => (a*d*f)*(w u*z u)+(b*c*f)*(v u*z u)) fairCoins at I3
  change Integrable (fun u => (b*d*e)*(v u*w u)+(b*d*f)*(v u*w u*z u)) fairCoins at I4
  have I12 : Integrable (fun u => (a*c*e+(b*c*e)*v u) + ((a*d*e)*w u + (a*c*f)*z u)) fairCoins := I1.add I2
  have I123 : Integrable (fun u => ((a*c*e+(b*c*e)*v u) + ((a*d*e)*w u + (a*c*f)*z u))
       + ((a*d*f)*(w u*z u)+(b*c*f)*(v u*z u))) fairCoins := I12.add I3
  rw [integral_add I123 I4, integral_add I12 I3, integral_add I1 I2,
      integral_add (integrable_const (a*c*e)) (g:=fun u => (b*c*e)*v u) ((intSign i).const_mul _),
      integral_add (f:=fun u => (a*d*e)*w u) (g:=fun u => (a*c*f)*z u) ((intSign j).const_mul _) ((intSign k).const_mul _),
      integral_add (f:=fun u => (a*d*f)*(w u*z u)) (g:=fun u => (b*c*f)*(v u*z u)) ((intSigns j k).const_mul _) ((intSigns i k).const_mul _),
      integral_add (f:=fun u => (b*d*e)*(v u*w u)) (g:=fun u => (b*d*f)*(v u*w u*z u)) ((intSigns i j).const_mul _) ((intThree i j k).const_mul _)]
  simp only [v,w,z,coordSign,integral_const_mul, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,one_smul,
    signs_mean,signs_cov,signs_triple,mul_zero,add_zero]
  split_ifs <;> ring


def offset0 (c : Component) (p : Fin 4) := offset c (-(p.val:ℤ))

def twoNoise (c : Component) (p : Fin 4) (j k : ℤ) : ℝ :=
  if coinIndex c (j-p.val) = coinIndex c (k-p.val) then noise c (j-p.val)*noise c (k-p.val) else 0

private theorem offset_factor (c : Component) (p : Fin 4) (j : ℤ) :
    offset c (j-p.val) = parity j * offset0 c p := by
  cases c with
  | inr n => simp [offset,offset0]
  | inl i =>
    by_cases hi : i=1
    · simp [offset,offset0,hi]
    · simp only [offset,offset0,hi,if_false,parity]
      split_ifs <;> norm_num <;> omega

private def centeredTripleAt (c : Component) (p : Fin 4) (i j k : ℤ) : ℝ :=
  ∫ u, ((readSite c p i u:ℝ)-1/2)*((readSite c p j u:ℝ)-1/2)*
    ((readSite c p k u:ℝ)-1/2) ∂fairCoins

private theorem centeredTripleAt_eq (c : Component) (p : Fin 4) (i j k : ℤ) :
    centeredTripleAt c p i j k =
      (parity i*parity j*parity k)*(offset0 c p)^3 +
      parity i*(offset0 c p*twoNoise c p j k) +
      parity j*(offset0 c p*twoNoise c p i k) +
      parity k*(offset0 c p*twoNoise c p i j) := by
  unfold centeredTripleAt
  simp_rw [centered_site]
  rw [show (∫ u : Coins, (offset c (i-p.val) + noise c (i-p.val)*sign (u (coinIndex c (i-p.val))))*
      (offset c (j-p.val) + noise c (j-p.val)*sign (u (coinIndex c (j-p.val))))*
      (offset c (k-p.val) + noise c (k-p.val)*sign (u (coinIndex c (k-p.val)))) ∂fairCoins) = _
      from affine_triple _ _ _ _ _ _ _ _ _]
  simp only [offset_factor, twoNoise]
  ring

def phaseCoeff (c : Component) (j k : ℤ) : ℝ :=
  ∑ p : Fin 4, (offset0 c p * twoNoise c p j k)/4

private theorem sum_offset_cube (c : Component) : (∑ p : Fin 4, (offset0 c p)^3 / 4) = 0 := by
  cases c with
  | inr n => simp [offset0,offset]
  | inl i =>
    by_cases hh : i=1 <;> norm_num [offset0,offset,hh,parity,Fin.sum_univ_four,
      show ((3:Fin 4).val:ℤ)=3 by rfl]

private theorem phase_triple (c : Component) (i j k : ℤ) :
    (∑ p : Fin 4, centeredTripleAt c p i j k / 4) =
      parity i*phaseCoeff c j k + parity j*phaseCoeff c i k + parity k*phaseCoeff c i j := by
  simp only [centeredTripleAt_eq,add_div, mul_div_assoc, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_offset_cube, mul_zero, zero_add,phaseCoeff]

private theorem phaseCoeff_other (c : Component) (hc : c ≠ .inl 0) (j k : ℤ) :
    phaseCoeff c j k = 0 := by
  cases c with
  | inr n => simp [phaseCoeff,offset0,offset]
  | inl i =>
    fin_cases i
    · exact (hc rfl).elim
    · simp [phaseCoeff,offset0,offset]
    · simp [phaseCoeff,twoNoise,noise,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide]

/-- The coefficient multiplying the alternating free index in the C component
of the mixture, with its component probability included. -/
def tripleCoeff (j k : ℤ) : ℝ := (1/16)*phaseCoeff (.inl 0) j k

theorem tripleCoeff_comm (i j : ℤ) : tripleCoeff i j = tripleCoeff j i := by
  unfold tripleCoeff phaseCoeff
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  simp only [twoNoise]
  by_cases h : coinIndex (.inl 0) (i-p.val) = coinIndex (.inl 0) (j-p.val)
  · rw [if_pos h, if_pos h.symm, mul_comm (noise (.inl 0) (i-p.val)) (noise (.inl 0) (j-p.val))]
  · simp [h,Ne.symm h]

theorem tripleCoeff_bound (j k : ℤ) : |tripleCoeff j k| ≤ 1 := by
  have h (p : Fin 4) : |(offset0 (.inl 0) p * twoNoise (.inl 0) p j k) / 4| ≤ 1/4 := by
    simp only [offset0,offset,noise,twoNoise,parity,show (0:Fin 3) ≠ 1 by decide,
      if_false,if_true]
    split_ifs <;> norm_num <;> norm_num [abs_of_pos (by norm_num : (0:ℝ)<1/8)]
  have hb : |phaseCoeff (.inl 0) j k| ≤ 1 := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact (Finset.sum_le_sum (fun p _ => h p)).trans (by norm_num)
  rw [tripleCoeff,abs_mul, abs_of_pos (by norm_num : 0<(1/16:ℝ))]
  linarith


/-- Bounded centered triple moments under the actual countably mixed law, in
the alternating-free-index form used for strict Fourier matching. -/
theorem mimic_centered_triples (i j k : ℤ) :
    (∫ N, siteFluctuation i N * siteFluctuation j N * siteFluctuation k N ∂latticeLaw) =
      parity i * tripleCoeff j k + parity j * tripleCoeff i k + parity k * tripleCoeff i j := by
  classical
  let f (a : SampleSpace) := siteFluctuation i (sample a)*siteFluctuation j (sample a)*
    siteFluctuation k (sample a)
  have ms := ((measurable_siteFluctuation i).mul (measurable_siteFluctuation j)).mul (measurable_siteFluctuation k)
  have hb (a : SampleSpace) (i : ℤ) : |siteFluctuation i (sample a)| ≤ 2 := by
    unfold siteFluctuation
    have h : ((sample a i:ℕ):ℝ) ≤ 2 := by exact_mod_cast readSite_le_two _ _ i _
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (sample a i)]
  have hi : Integrable f sourceLaw := (integrable_const (μ:=sourceLaw) (8:ℝ)).mono'
    (ms.comp measurable_sample).aestronglyMeasurable (.of_forall fun a => by
      simp only [f,Real.norm_eq_abs,abs_mul]
      calc
        _ ≤ (2:ℝ)*2*2 := mul_le_mul (mul_le_mul (hb a i) (hb a j) (abs_nonneg _) (by norm_num))
          (hb a k) (abs_nonneg _) (by norm_num)
        _ = _ := by norm_num)
  let C : Component := .inl 0
  let V := parity i*phaseCoeff C j k + parity j*phaseCoeff C i k + parity k*phaseCoeff C i j
  have hphase (c : Component) :
      (∫ p, (∫ u, f (u,p,c) ∂fairCoins) ∂(Work2.Sharpness.uniformPMF (Fin 4)).toMeasure) =
          ({C}:Set Component).indicator (fun _ => V) c := by
    rw [integral_fintype Integrable.of_finite]
    change (∑ p : Fin 4, (Work2.Sharpness.uniformPMF (Fin 4)).toMeasure.real {p} • centeredTripleAt c p i j k) = _
    simp only [measureReal_def,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      Work2.Sharpness.uniformPMF_apply,Fintype.card_fin,ENNReal.toReal_inv,ENNReal.toReal_ofNat,
      smul_eq_mul,← div_eq_inv_mul,phase_triple]
    by_cases h : c=C
    · subst c
      simpa [V] using phase_triple C i j k
    · simp [h]
      simpa [phaseCoeff_other c h] using phase_triple c i j k
  calc
    _ = ∫ a, f a ∂sourceLaw := integral_map measurable_sample.aemeasurable ms.aestronglyMeasurable
    _ = ∫ c, ({C}:Set Component).indicator (fun _ => V) c ∂componentChoice.toMeasure := by
      rw [sourceLaw,integral_prod_symm _ hi,integral_prod_symm _ hi.integral_prod_right]
      simp_rw [hphase]
    _ = _ := by
      rw [integral_indicator (measurableSet_singleton C),setIntegral_const,measureReal_def,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      change (ENNReal.ofReal (selectionWeight C)).toReal • V = _
      rw [ENNReal.toReal_ofReal (selectionWeight_pos C).le, smul_eq_mul]
      norm_num [C,V,selectionWeight,tripleCoeff,show (0:Fin 3) ≠ 1 by decide]
      ring

private theorem parity_add' (i a : ℤ) : parity (i+a) = parity i * parity a := by
  simp only [parity]
  split_ifs <;> norm_num <;> omega

private theorem parity_cases' (i : ℤ) : parity i = 1 ∨ parity i = -1 := by
  simp only [parity]
  split <;> simp

/-- The alternating kernel transforms with the diagonal translation. This
also follows from the stationary triple identity: the triples (i,i,i) recover
the diagonal and the triples (i,i,j) then recover each off-diagonal entry. -/
theorem tripleCoeff_shift (i j a : ℤ) : tripleCoeff (i+a) (j+a) = parity a * tripleCoeff i j := by
  have moments (i j k : ℤ) :
      parity i*tripleCoeff j k + parity j*tripleCoeff i k + parity k*tripleCoeff i j =
      (parity i*parity a)*tripleCoeff (j+a) (k+a) +
      (parity j*parity a)*tripleCoeff (i+a) (k+a) + (parity k*parity a)*tripleCoeff (i+a) (j+a) := by
    let g (N : ℤ → ℕ) := siteFluctuation i N*siteFluctuation j N*siteFluctuation k N
    have hm : Measurable g := ((measurable_siteFluctuation i).mul (measurable_siteFluctuation j)).mul (measurable_siteFluctuation k)
    have h := integral_map (μ:=latticeLaw) (latticeLaw_shift a).measurable.aemeasurable (f:=g) hm.aestronglyMeasurable
    rw [(latticeLaw_shift a).map_eq] at h
    change (∫ N, siteFluctuation i N*siteFluctuation j N*siteFluctuation k N ∂latticeLaw) =
      ∫ N, siteFluctuation (i+a) N*siteFluctuation (j+a) N*siteFluctuation (k+a) N ∂latticeLaw at h
    simpa only [mimic_centered_triples,parity_add'] using h
  have diag : tripleCoeff (i+a) (i+a) = parity a*tripleCoeff i i := by
    have h := moments i i i
    rcases parity_cases' i with hi|hi <;> rcases parity_cases' a with ha|ha <;>
      simp only [hi,ha,one_mul,neg_one_mul,neg_neg] at * <;> linarith
  have h := moments i i j
  rw [diag] at h
  rcases parity_cases' i with hi|hi <;> rcases parity_cases' a with ha|ha <;>
    simp only [hi,ha,one_mul,neg_one_mul,mul_one,mul_neg_one,neg_neg,neg_mul,mul_neg] at * <;> linarith

#print axioms tripleCoeff_shift
#print axioms tripleCoeff_comm
#print axioms signs_triple
#print axioms tripleCoeff_bound
#print axioms mimic_centered_triples
end Work2.Sharpness
