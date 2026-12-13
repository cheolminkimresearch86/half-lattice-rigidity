module

public import Work2.TensorCellError
public import Work2.PositiveBand

@[expose] public section

/-! Strictness of the actual finite tensor quadrature terms,
and quantitative choices of cutoff and mesh for a fixed Schwartz function. -/
noncomputable section
open Set Finset MeasureTheory
namespace Work2.Arithmetic
open Model

theorem coordinate_phase_product {n : ℕ} (x ω : Coordinates n) :
    phase x ω = ∏ i, modulation (ω i) (x i) := by
  unfold phase modulation
  rw [←Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro i _;ring

theorem retained_strict_tensor {n K : ℕ} {a σ : ℝ} (ha : 0<a)
    (hmesh : n/(2*(K:ℝ))+n*a < σ) (j : ↥(retained (n:=n) K σ)) :
    ∃ G : SchwartzMap (Coordinates n) ℂ, StrictTest G ∧ ∀ x,
      G x=∏ i, (modulation (center K j.val i) (x i)*(Cutoffs.chi (a*x i):ℂ)) := by
  let ξ := center K j.val
  have h : Band.HasBand (bandwidth ξ) (fun x => coordinateWave ξ x) :=
    ⟨Measure.dirac ξ,inferInstance,by simp,fun x => by simp⟩
  have hh := (Finset.mem_filter.mp j.property).2
  obtain ⟨G,hg,hx⟩ := Band.strict_taper h ha (by dsimp [ξ];linarith)
  refine ⟨G,hg,fun x => ?_⟩
  rw [hx,Finset.prod_mul_distrib,←coordinate_phase_product]
  rfl

theorem cutoff_and_mesh {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ)
    {σ ε : ℝ} (hσ : 0<σ) (hε : 0<ε)
    (hF : ∀ ξ∈Function.support (fourier F), bandwidth ξ≤2-σ) :
    ∃ (a : ℝ) (K : ℕ), 0<a ∧ 0<K ∧ n/(2*(K:ℝ))+n*a < σ ∧
      weightedNorm (fun x => F x-(taper a x:ℂ)*F x) < ε/2 ∧
      weightedNorm (fun x => (taper a x:ℂ)*(quadrature K σ F x-F x)) < ε/2 := by
  obtain ⟨C,hC,hc⟩ := cutoff_error_bound F
  let a := min (ε/(4*(C+1))) (σ/(4*((n:ℝ)+1)))
  have ha : 0<a := lt_min (by positivity) (by positivity)
  have hCa : C*a < ε/2 := by
    have hh := (le_div_iff₀ (show (0:ℝ)<4*(C+1) by positivity)).1 (min_le_left (ε/(4*(C+1))) (σ/(4*((n:ℝ)+1))))
    change a*(4*(C+1))≤ε at hh;nlinarith
  have hna : n*a<σ/2 := by
    have hh := (le_div_iff₀ (show (0:ℝ)<4*((n:ℝ)+1) by positivity)).1 (min_le_right (ε/(4*(C+1))) (σ/(4*((n:ℝ)+1))))
    change a*(4*((n:ℝ)+1))≤σ at hh;nlinarith
  obtain ⟨D,hD,hd⟩ := tapered_quadrature_bound F hσ.le ha hF
  obtain ⟨K,hK⟩ := exists_nat_gt (max 0 (max ((n:ℝ)/σ) (D*(n:ℝ)/ε)))
  have hk' : (0:ℝ)<K := (le_max_left _ _).trans_lt hK
  have hk : 0<K := by exact_mod_cast hk'
  have hn := ((le_max_left ((n:ℝ)/σ) (D*(n:ℝ)/ε)).trans (le_max_right 0 _)).trans_lt hK
  have hDk := ((le_max_right ((n:ℝ)/σ) (D*(n:ℝ)/ε)).trans (le_max_right 0 _)).trans_lt hK
  have hn' := (div_lt_iff₀ hσ).1 hn
  have hd' := (div_lt_iff₀ hε).1 hDk
  refine ⟨a,K,ha,hk,?_,?_,?_⟩
  · have hh : (n:ℝ)/(2*K)<σ/2 := (div_lt_iff₀ (by positivity)).2 (by linarith);linarith
  · exact (hc a).trans_lt (by simpa only [abs_of_pos ha] using hCa)
  · apply (hd K hk).trans_lt
    rw [←mul_div_assoc]
    exact (div_lt_iff₀ (by positivity)).2 (by linarith)

end Work2.Arithmetic
