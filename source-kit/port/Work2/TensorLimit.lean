module

public import Work2.TensorCellApproximation

@[expose] public section

/-! Continuous extension of tensor convergence in the printed strict band.
The two expected-statistic bounds are explicitly separate from this functional
analytic lemma. -/
noncomputable section
open Set Finset MeasureTheory Filter
open scoped Topology
namespace Work2.Arithmetic
open Model
def TensorProbe {n : ℕ} (G : SchwartzMap (Coordinates n) ℂ) := StrictTest G ∧
  ∃ (ω : Coordinates n) (a : ℝ), 0<a ∧ (∑ i, (|ω i|+a))<2 ∧
    ∀ x,G x=∏ i, modulation (ω i) (x i)*(Cutoffs.chi (a*x i):ℂ)

theorem tensor_dense {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) (hs : StrictTest F)
    {ε : ℝ} (he : 0<ε) : ∃ (K : Type) (_ : Fintype K) (G : K → SchwartzMap (Coordinates n) ℂ)
    (c : K → ℂ), (∀ j,TensorProbe (G j)) ∧ weightedNorm (F-∑ j,c j • G j)<ε := by
  obtain ⟨a,k,σ,ha,_,_,hm,hG,hclose⟩ := finite_tensor_approximation F hs he
  choose G hS hp using hG
  let K := ↥(retained (n:=n) k σ)
  let c := fun j : K => (∫ u in gridBox k j.val, fourier F u)
  refine ⟨K,inferInstance,G,c,?_,?_⟩
  · intro j
    refine ⟨hS j,center k j.val,a,ha,?_,hp j⟩
    have hret := (mem_filter.mp j.property).2
    simp only [Finset.sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    change bandwidth (center k j.val)+n*a<2
    linarith
  · convert hclose using 2
    funext x
    apply congrArg (F x-·)
    let ev : SchwartzMap (Coordinates n) ℂ →+ ℂ := ⟨⟨fun S => S x,rfl⟩, fun _ _ => rfl⟩
    change ev (∑ j : K,c j • G j)=_
    rw [map_sum,quadrature,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change c j*G j x=_
    simp [hp,c,taper,Finset.prod_mul_distrib,←coordinate_phase_product];ring

theorem tensor_limit_extension {n : ℕ}
    (S : ℝ → SchwartzMap (Coordinates n) ℂ →ₗ[ℂ] ℂ) (R : SchwartzMap (Coordinates n) ℂ →ₗ[ℂ] ℂ)
    {C : ℝ} (hc : 0≤C)
    (hS : ∀ᶠ V : ℝ in atTop, ∀ G, ‖S V G‖ ≤ C*weightedNorm G)
    (hR : ∀ G, ‖R G‖ ≤ C*weightedNorm G)
    (hT : ∀ G, TensorProbe G → Tendsto (fun V => S V G) atTop (𝓝 (R G)))
    (F : SchwartzMap (Coordinates n) ℂ) (hf : StrictTest F) :
    Tendsto (fun V => S V F) atTop (𝓝 (R F)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨I,hin,G,c,hGp,happrox⟩ := tensor_dense F hf (show 0<ε/(4*(C+1)) by positivity)
  let Q := ∑ j, c j • G j
  have hlim : Tendsto (fun V => S V Q) atTop (𝓝 (R Q)) := by
    dsimp only [Q];simp only [map_sum,map_smul,smul_eq_mul]
    exact tendsto_finsetSum _ (fun j _ => tendsto_const_nhds.mul (hT _ (hGp j)))
  have hCn : C*weightedNorm (F-Q)<ε/4 := by
    have hh := (lt_div_iff₀ (show 0<4*(C+1) by positivity)).mp happrox
    by_cases hx : 0≤weightedNorm (F-Q)
    · change weightedNorm (F-Q)*(4*(C+1))<ε at hh;nlinarith only [hh,hx]
    · exact (mul_nonpos_of_nonneg_of_nonpos hc (le_of_not_ge hx)).trans_lt (by positivity)
  filter_upwards [hS,Metric.tendsto_nhds.mp hlim (ε/2) (by positivity)] with V hv hV
  have H₁ := hv (F-Q)
  have H₂ := hR (F-Q)
  rw [map_sub] at H₁ H₂
  rw [dist_eq_norm] at hV ⊢
  calc
    _ = ‖(S V F-S V Q)+(S V Q-R Q)+(-(R F-R Q))‖ := by congr 1;abel
    _ ≤ ‖(S V F-S V Q)+(S V Q-R Q)‖ + ‖-(R F-R Q)‖ := norm_add_le _ _
    _ ≤ (‖S V F-S V Q‖+‖S V Q-R Q‖)+‖R F-R Q‖ := by rw [norm_neg];gcongr;exact norm_add_le _ _
    _ < _ := by linarith only [H₁,H₂,hV,hCn]
end Work2.Arithmetic
