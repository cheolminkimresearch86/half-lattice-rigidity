module

public import Work2.W8RobustNegative
public import Work2.W8TripleParameters

@[expose] public section

/-! Integrating a uniform interior error and the explicit summable exterior envelope. -/
noncomputable section
open MeasureTheory Set Classical
open scoped ENNReal
namespace Work2.W8
open Model

theorem triple_error_grid {K : ℕ} (hK : 3≤K) (μ : Measure (Coordinates 2)) {A E : ℝ}
    (hA : 0≤A) (hE : 0≤E) (hc : ∀ p, μ (gapCell p)≤ENNReal.ofReal A) (g : Coordinates 2→ℝ≥0∞)
    (hin : ∀ p z, z∈gapCell p → max p.1.natAbs p.2.natAbs<K → g z≤ENNReal.ofReal E)
    (hout : ∀ p z, z∈gapCell p → g z≤432*ENNReal.ofReal (gridTriple p)) :
    (∫⁻ z, g z ∂μ) ≤ ENNReal.ofReal (A*((2*(K:ℝ)+1)^2*E+432*(100*(2+Real.log (4*(K:ℝ)))/(4*(K:ℝ))))) := by
  classical
  let I := Finset.Icc (-(K:ℤ)) (K:ℤ)
  let box := I ×ˢ I
  let U := fun p : ℤ×ℤ => if p∈box then ENNReal.ofReal E else 0
  let V := fun p : ℤ×ℤ => if K≤max p.1.natAbs p.2.natAbs then ENNReal.ofReal (gridTriple p) else 0
  have H (i : ℤ) (hi : i.natAbs<K) : i∈I := by
    change i ∈ Finset.Icc _ _
    rw [Finset.mem_Icc]
    omega
  have hs : ∑' p,U p = ENNReal.ofReal ((2*(K:ℝ)+1)^2*E) := by
    rw [tsum_eq_sum (s:=box) (fun i hi => by simp only [U,if_neg hi])]
    trans box.card • ENNReal.ofReal E
    · calc
        _ = ∑ _p ∈ box, ENNReal.ofReal E := Finset.sum_congr rfl fun p hp => if_pos hp
        _ = _ := Finset.sum_const _
    have eq : box.card = (2*K+1)^2 := by
      simp only [box,I,Finset.card_product,Int.card_Icc]
      have eq : ((K:ℤ)+1 - -(K:ℤ)).toNat=2*K+1 := by omega
      rw [eq,pow_two]
    rw [eq,nsmul_eq_mul,ENNReal.ofReal_mul (by positivity)]
    norm_cast
  have hM : 12 ≤ 4*(K:ℝ) := by exact_mod_cast (show 12≤4*K by omega)
  have hV : ∑' p,V p ≤ ENNReal.ofReal (100*(2+Real.log (4*(K:ℝ)))/(4*(K:ℝ))) := by
    simpa only [show (4*(K:ℝ))/4=(K:ℝ) by ring,Nat.ceil_natCast] using! gridTriple_log_tail hM
  have ht : 0 ≤ 100*(2+Real.log (4*(K:ℝ)))/(4*(K:ℝ)) := by
    have hlog := Real.log_nonneg (show 1≤4*(K:ℝ) by linarith)
    positivity
  apply (lintegral_grid_cover μ _ (fun p => U p + 432*V p) ?_).trans
  · calc
      _ ≤ ∑' p,(U p+432*V p)*ENNReal.ofReal A := ENNReal.tsum_le_tsum fun p => mul_le_mul_right (hc p) _
      _ = ((∑' p,U p)+432*∑' p,V p)*ENNReal.ofReal A := by
        rw [ENNReal.tsum_mul_right,ENNReal.tsum_add,ENNReal.tsum_mul_left]
      _ ≤ (ENNReal.ofReal ((2*(K:ℝ)+1)^2*E)+432*ENNReal.ofReal (100*(2+Real.log (4*(K:ℝ)))/(4*(K:ℝ))))*ENNReal.ofReal A := by
        rw [hs];gcongr
      _ = _ := by
        rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num : 0≤(432:ℝ))]
        norm_num
        ring
  · intro p z hz
    by_cases he : max p.1.natAbs p.2.natAbs<K
    · have hbox : p∈box := Finset.mem_product.mpr ⟨H _ ((le_max_left ..).trans_lt he),H _ ((le_max_right ..).trans_lt he)⟩
      exact (hin p z hz he).trans ((if_pos hbox : U p = _).symm.le.trans le_self_add)
    · apply (hout p z hz).trans
      dsimp only [V]
      rw [if_pos (le_of_not_gt he)]
      exact le_add_self

#print axioms triple_error_grid
end Work2.W8
