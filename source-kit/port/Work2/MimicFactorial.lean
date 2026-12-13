module

public import Work2.MimicCovariance
public import Work2.MimicTriples
public import Work2.TripleExpectation
public import Work2.ReferenceNull

@[expose] public section

/-! Label-distinct three-site multiplicities and the alternating error for the
actual nonsimple mimic, including every equality pattern among locations. -/
noncomputable section
open MeasureTheory Set
namespace Work2.Sharpness

def diag (i j : ℤ) : ℝ := if i=j then 1 else 0

private theorem falling2_poly (n : ℕ) : (falling2 n:ℝ) = (n:ℝ)^2-n := by
  cases n <;> simp [falling2] <;> ring

private theorem falling3_poly (n : ℕ) : (falling3 n:ℝ) = (n:ℝ)^3-3*(n:ℝ)^2+2*n := by
  rcases n with _|n <;> try norm_num [falling3]
  rcases n with _|n <;> simp [falling3] <;> ring

theorem pattern_triple_poly (N : ℤ → ℕ) (i j k : ℤ) :
    (Model.patternMultiplicity N ![i,j,k]:ℝ) =
      (N i:ℝ)*N j*N k - diag j k*((N i:ℝ)*N j) - diag k i*((N j:ℝ)*N k) -
        diag i j*((N k:ℝ)*N i) + 2*diag i j*diag j k*N i := by
  have he : Model.tripleSites ((j-i,k-i),i) = ![i,j,k] := by
    ext s; fin_cases s <;> simp [Model.tripleSites]
  rw [←he,Model.multiplicity_triple]
  by_cases h : j=i <;> by_cases h' : k=i <;> by_cases h'' : j=k <;>
    simp_all [anchoredTripleCount,diag,falling2_poly,falling3_poly,sub_eq_zero,Ne.symm] <;> ring

def nAt (i : ℤ) (N : ℤ → ℕ) : ℝ := N i
private theorem meas_nAt (i : ℤ) : Measurable (nAt i) :=
  (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (measurable_pi_apply i)
private theorem norm_nAt (i : ℤ) : ∀ᵐ N ∂latticeLaw, ‖nAt i N‖ ≤ 2 := by
  filter_upwards [lattice_sites_bounded] with N h
  simpa [nAt] using (show (N i:ℝ) ≤ 2 by exact_mod_cast h i)
private theorem int_nAt (i : ℤ) : Integrable (nAt i) latticeLaw :=
  (integrable_const (μ:=latticeLaw) (2:ℝ)).mono' (meas_nAt i).aestronglyMeasurable (norm_nAt i)
private theorem int_nAt2 (i j : ℤ) : Integrable (fun N => nAt i N*nAt j N) latticeLaw :=
  (integrable_const (μ:=latticeLaw) (4:ℝ)).mono' ((meas_nAt i).mul (meas_nAt j)).aestronglyMeasurable
    (by filter_upwards [norm_nAt i,norm_nAt j] with N a b; rw [norm_mul]; nlinarith [mul_le_mul a b (norm_nonneg _) (by norm_num)])
private theorem int_nAt3 (i j k : ℤ) :
    Integrable (fun N => nAt i N*nAt j N*nAt k N) latticeLaw :=
  (integrable_const (μ:=latticeLaw) (8:ℝ)).mono'
    (((meas_nAt i).mul (meas_nAt j)).mul (meas_nAt k)).aestronglyMeasurable (by
      filter_upwards [norm_nAt i,norm_nAt j,norm_nAt k] with N a b c
      simp only [norm_mul]
      exact (mul_le_mul (mul_le_mul a b (norm_nonneg _) (by norm_num)) c (norm_nonneg _) (by norm_num)).trans (by norm_num))

private theorem mean_nAt (i : ℤ) : (∫ N, nAt i N ∂latticeLaw) = 1/2 := by
  have h := integral_map (μ:=latticeLaw) (latticeLaw_shift i).measurable.aemeasurable (meas_nAt 0).aestronglyMeasurable
  rw [(latticeLaw_shift i).map_eq] at h
  simpa [nAt,occupation_mean] using h.symm

def rawPair (i j : ℤ) : ℝ := ∫ N, nAt i N*nAt j N ∂latticeLaw
def rawTriple (i j k : ℤ) : ℝ := ∫ N, nAt i N*nAt j N*nAt k N ∂latticeLaw

private theorem parity_difference (i j : ℤ) : parity (j-i) = parity i * parity j := by
  simp only [parity]
  split_ifs <;> first | omega | norm_num

theorem rawPair_eq (i j : ℤ) :
    rawPair i j = 1/4+referenceCov (j-i)+parity i*parity j/32 := by
  have h := occupationCov_lag latticeLaw (fun i => by simpa [add_comm] using latticeLaw_shift i) i j
  rw [mimic_covariance,parity_difference] at h
  have he (N : ℤ → ℕ) : siteFluctuation i N*siteFluctuation j N =
    nAt i N*nAt j N - nAt i N/2 - nAt j N/2 + 1/4 := by simp [nAt,siteFluctuation];ring
  simp_rw [he] at h
  have h₁ : Integrable (fun N => nAt i N*nAt j N - nAt i N/2) latticeLaw :=
    (int_nAt2 i j).sub ((int_nAt i).div_const _)
  have h₂ : Integrable (fun N => nAt i N*nAt j N - nAt i N/2 -nAt j N/2) latticeLaw :=
    h₁.sub ((int_nAt j).div_const _)
  rw [integral_add h₂ (integrable_const _),integral_sub h₁ ((int_nAt j).div_const _),
    integral_sub (int_nAt2 i j) ((int_nAt i).div_const _),integral_div,integral_div,
    mean_nAt i,mean_nAt j,integral_const,measureReal_def, measure_univ, ENNReal.toReal_one,one_smul] at h
  dsimp [rawPair];linarith

theorem rawTriple_eq (i j k : ℤ) :
    rawTriple i j k =
      (∫ N, siteFluctuation i N*siteFluctuation j N*siteFluctuation k N ∂latticeLaw) +
        (rawPair i j+rawPair j k+rawPair k i)/2-1/4 := by
  have he (N : ℤ → ℕ) : siteFluctuation i N*siteFluctuation j N*siteFluctuation k N =
    nAt i N*nAt j N*nAt k N - (nAt i N*nAt j N+nAt j N*nAt k N+nAt k N*nAt i N)/2 +
    (nAt i N+nAt j N+nAt k N)/4 - 1/8 := by simp [nAt,siteFluctuation];ring
  simp_rw [he]
  have hp : Integrable (fun N => nAt i N*nAt j N+nAt j N*nAt k N) latticeLaw :=
    (int_nAt2 i j).add (int_nAt2 j k)
  have hq : Integrable (fun N => nAt i N*nAt j N+nAt j N*nAt k N+nAt k N*nAt i N) latticeLaw :=
    hp.add (int_nAt2 k i)
  have ha : Integrable (fun N => nAt i N+nAt j N) latticeLaw := (int_nAt i).add (int_nAt j)
  have hb : Integrable (fun N => nAt i N+nAt j N+nAt k N) latticeLaw := ha.add (int_nAt k)
  have hc : Integrable (fun N => nAt i N*nAt j N*nAt k N -
    (nAt i N*nAt j N+nAt j N*nAt k N+nAt k N*nAt i N)/2) latticeLaw :=
    (int_nAt3 i j k).sub (hq.div_const _)
  have hd : Integrable (fun N => nAt i N*nAt j N*nAt k N -
    (nAt i N*nAt j N+nAt j N*nAt k N+nAt k N*nAt i N)/2+(nAt i N+nAt j N+nAt k N)/4) latticeLaw :=
    hc.add (hb.div_const _)
  rw [integral_sub hd (integrable_const _),integral_add hc (hb.div_const _),
    integral_sub (int_nAt3 i j k) (hq.div_const _),integral_div,integral_div,
    integral_add hp (int_nAt2 k i),integral_add (int_nAt2 i j) (int_nAt2 j k),
    integral_add ha (int_nAt k),integral_add (int_nAt i) (int_nAt j),mean_nAt,mean_nAt,mean_nAt,
    integral_const,measureReal_def, measure_univ, ENNReal.toReal_one,one_smul]
  dsimp [rawPair,rawTriple];ring

theorem factorial_raw_triple (i j k : ℤ) :
    (∫ N, (Model.patternMultiplicity N ![i,j,k]:ℝ) ∂latticeLaw) =
      rawTriple i j k - diag j k*rawPair i j - diag k i*rawPair j k -
        diag i j*rawPair k i + diag i j*diag j k := by
  simp_rw [pattern_triple_poly]
  change (∫ N, nAt i N*nAt j N*nAt k N - _*(nAt i N*nAt j N) - _*(nAt j N*nAt k N) -
    _*(nAt k N*nAt i N) + _*nAt i N ∂latticeLaw) = _
  have h₁ : Integrable (fun N => nAt i N*nAt j N*nAt k N-diag j k*(nAt i N*nAt j N)) latticeLaw :=
    (int_nAt3 i j k).sub ((int_nAt2 i j).const_mul _)
  have h₂ : Integrable (fun N => nAt i N*nAt j N*nAt k N-diag j k*(nAt i N*nAt j N)-
    diag k i*(nAt j N*nAt k N)) latticeLaw := h₁.sub ((int_nAt2 j k).const_mul _)
  have h₃ : Integrable (fun N => nAt i N*nAt j N*nAt k N-diag j k*(nAt i N*nAt j N)-
    diag k i*(nAt j N*nAt k N)-diag i j*(nAt k N*nAt i N)) latticeLaw := h₂.sub ((int_nAt2 k i).const_mul _)
  rw [integral_add h₃ ((int_nAt i).const_mul _),integral_sub h₂ ((int_nAt2 k i).const_mul _),
    integral_sub h₁ ((int_nAt2 j k).const_mul _),integral_sub (int_nAt3 i j k) ((int_nAt2 i j).const_mul _)]
  simp_rw [integral_const_mul,mean_nAt,rawTriple,rawPair]
  ring

private def siteKernel (i j : ℤ) := halfSine (j-i)
private theorem siteKernel_comm (i j : ℤ) : siteKernel i j = siteKernel j i := by
  rw [siteKernel,siteKernel,show j-i = -(i-j) by omega,halfSine_neg]
private theorem siteKernel_self (i : ℤ) : siteKernel i i = 1 := by simp [siteKernel]

private theorem determinant_grid (i j k : ℤ) :
    Model.sineDensity ![(i:ℝ)/2,(j:ℝ)/2,(k:ℝ)/2] =
      1-(siteKernel i j)^2-(siteKernel j k)^2-(siteKernel k i)^2+
        2*siteKernel i j*siteKernel j k*siteKernel k i := by
  have h (v w : ℤ) : sineKernel ((v:ℝ)/2-(w:ℝ)/2) = siteKernel w v := by
    simp [siteKernel,halfSine,sub_div]
  refine (Matrix.det_fin_three (sineGram ![(i:ℝ)/2,(j:ℝ)/2,(k:ℝ)/2])).trans ?_
  simp [sineGram,h,siteKernel_comm j i,siteKernel_comm k j,
    siteKernel_comm i k]
  ring

def binaryPair (i j : ℤ) : ℝ := 1/4+referenceCov (j-i)
private theorem binaryPair_value (i j : ℤ) :
    binaryPair i j = 1/4+diag i j/2-(siteKernel i j)^2/4 := by
  simp only [binaryPair,referenceCov,diag,siteKernel]
  split_ifs <;> first | omega | ring

/-- Raw binary reference moments with their label partitions removed reproduce
the actual three-by-three half-discrete sine determinant, even on all diagonals. -/
theorem binary_reference_poly (i j k : ℤ) :
    (binaryPair i j+binaryPair j k+binaryPair k i)/2-1/4 -
      diag j k*binaryPair i j-diag k i*binaryPair j k-diag i j*binaryPair k i+
      diag i j*diag j k = Model.sineDensity ![(i:ℝ)/2,(j:ℝ)/2,(k:ℝ)/2]/8 := by
  simp_rw [binaryPair_value,determinant_grid]
  by_cases h₁ : i=j
  · subst j; by_cases h : i=k
    · subst k; simp [diag,siteKernel_self];norm_num
    · simp [diag,h,(Ne.symm h),siteKernel_self,siteKernel_comm k i];ring
  by_cases h₂ : j=k
  · subst k; simp [diag,h₁,(Ne.symm h₁),siteKernel_self,siteKernel_comm j i];ring
  by_cases h₃ : i=k
  · subst k; simp [diag,h₁,(Ne.symm h₁),siteKernel_self,siteKernel_comm j i];ring
  have hzero := halfSine_triangle_distinct_zero i j k h₁ h₃ h₂
  change siteKernel i j * siteKernel i k * siteKernel j k = 0 at hzero
  rw [siteKernel_comm i k] at hzero
  simp only [diag,if_neg h₁,if_neg h₂,if_neg (Ne.symm h₃),zero_mul,add_zero,sub_zero]
  linear_combination -hzero/4

def factorialError (j k : ℤ) : ℝ := tripleCoeff j k + parity j/64 - diag j k*parity j/32

theorem factorialError_bound (j k : ℤ) : |factorialError j k| ≤ 2 := by
  have h := tripleCoeff_bound j k
  rw [abs_le] at h ⊢
  unfold factorialError diag parity
  split_ifs <;> constructor <;> linarith

theorem factorialError_shift (j k a : ℤ) :
    factorialError (j+a) (k+a) = parity a * factorialError j k := by
  have h : parity (j+a) = parity a*parity j := by
    simp only [parity];split_ifs <;> first | omega | norm_num
  simp only [factorialError,tripleCoeff_shift,h,diag,add_left_inj]
  ring

theorem mimic_factorial_triples (i j k : ℤ) :
    (∫ N, (Model.patternMultiplicity N ![i,j,k]:ℝ) ∂latticeLaw) =
      Model.sineDensity ![(i:ℝ)/2,(j:ℝ)/2,(k:ℝ)/2]/8 +
        (parity i*factorialError j k+parity j*factorialError k i+parity k*factorialError i j) := by
  rw [factorial_raw_triple,rawTriple_eq,mimic_centered_triples,tripleCoeff_comm i k,
    ← binary_reference_poly]
  simp_rw [rawPair_eq,factorialError,binaryPair]
  ring

#print axioms pattern_triple_poly
#print axioms rawPair_eq
#print axioms rawTriple_eq
#print axioms factorial_raw_triple
#print axioms binary_reference_poly
#print axioms factorialError_bound
#print axioms factorialError_shift
#print axioms mimic_factorial_triples
end Work2.Sharpness
