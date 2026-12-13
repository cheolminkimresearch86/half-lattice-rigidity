module

public import Work2.TensorStrict

@[expose] public section

/-! The full weighted-cell norm approximation in Appendix B.1, by a
finite sum of tapered and modulated tensors from the retained mesh. -/
noncomputable section
open MeasureTheory Set Finset SchwartzMap
namespace Work2.Arithmetic
open Model
private def imageCell {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) (j : Fin n → ℤ) :=
  (fun x => ‖F x‖ * ∏ i, logWeight (j i)) '' unitCell j
private theorem image_bound {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) (j : Fin n → ℤ) :
    BddAbove (imageCell F j) := by
  refine ⟨(SchwartzMap.seminorm ℝ 0 0 F)*∏ i, logWeight (j i),?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact mul_le_mul_of_nonneg_right (F.norm_le_seminorm ℝ x) (prod_nonneg (fun _ _ => logWeight_nonneg _))

theorem norm_sub_le {n : ℕ} (F G : SchwartzMap (Coordinates n) ℂ) :
    weightedNorm (F-G)≤weightedNorm F+weightedNorm G := by
  rw [weightedNorm,weightedNorm,weightedNorm,←(weighted_cell_summable F).tsum_add (weighted_cell_summable G)]
  apply (weighted_cell_summable (F-G)).tsum_le_tsum _ ((weighted_cell_summable F).add (weighted_cell_summable G))
  intro j
  have hne : (unitCell j).Nonempty := ⟨fun i => j i, fun i => ⟨le_rfl,by linarith⟩⟩
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨x,hx,rfl⟩
  let w := ∏ i,logWeight (j i)
  have hw : 0≤w := prod_nonneg (fun _ _ => logWeight_nonneg _)
  calc
    _ ≤ (‖F x‖+‖G x‖)*w := mul_le_mul_of_nonneg_right (_root_.norm_sub_le _ _) hw
    _ = ‖F x‖*w+‖G x‖*w := add_mul _ _ _
    _ ≤ _ := add_le_add (le_csSup (image_bound F j) ⟨x,hx,rfl⟩) (le_csSup (image_bound G j) ⟨x,hx,rfl⟩)

private theorem tempered {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) : Function.HasTemperateGrowth F :=
  ⟨F.smooth', fun j => ⟨0,SchwartzMap.seminorm ℝ 0 j F, fun x => by simpa using F.norm_iteratedFDeriv_le_seminorm ℝ j x⟩⟩

theorem tensor_error_split {n K : ℕ} (F : SchwartzMap (Coordinates n) ℂ)
    {a σ : ℝ} (ha : 0<a) (hm : n/(2*(K:ℝ))+n*a<σ) :
    weightedNorm (fun x => F x-(taper a x:ℂ)*quadrature K σ F x) ≤
      weightedNorm (fun x => F x-(taper a x:ℂ)*F x) +
      weightedNorm (fun x => (taper a x:ℂ)*(quadrature K σ F x-F x)) := by
  have hterms := retained_strict_tensor (n:=n) (K:=K) ha hm
  choose G hGs hG using hterms
  obtain ⟨T,hT,_⟩ := Band.taperSchwartz (n:=n) ha
  let TF := (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (tempered F)) T
  have ht (x : Coordinates n) : TF x=(taper a x:ℂ)*F x := by
    change T x*F x=_;rw [hT];simp [taper]
  let Q : SchwartzMap (Coordinates n) ℂ := ∑ j : ↥(retained (n:=n) K σ), (∫ u in gridBox K j.val, fourier F u) • G j
  have hq (x : Coordinates n) : Q x=(taper a x:ℂ)*quadrature K σ F x := by
    dsimp only [Q,quadrature]
    let ev : SchwartzMap (Coordinates n) ℂ →+ ℂ := ⟨⟨fun S => S x,rfl⟩,fun _ _ => rfl⟩
    change ev (∑ j : ↥(retained (n:=n) K σ), (∫ u in gridBox K j.val, fourier F u) • G j) = _
    rw [map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    change (∫ u in gridBox K j.val, fourier F u) * (G j x) = _
    simp only [hG,Finset.prod_mul_distrib,←coordinate_phase_product]
    simp [taper];ring
  have hs0 := norm_sub_le (F-TF) (Q-TF)
  have eq₀ : (⇑((F-TF)-(Q-TF)))=(fun x => F x-(taper a x:ℂ)*quadrature K σ F x) := by
    funext x;change (F x-TF x)-(Q x-TF x)=_;rw [hq];ring
  have eq₁ : (⇑(F-TF))=(fun x => F x-(taper a x:ℂ)*F x) := by funext x;exact congrArg (F x-·) (ht x)
  have eq₂ : (⇑(Q-TF))=(fun x => (taper a x:ℂ)*(quadrature K σ F x-F x)) := by
    funext x;change Q x-TF x=_;rw [hq,ht];ring
  rw [eq₀,eq₁,eq₂] at hs0
  exact hs0

theorem finite_tensor_approximation {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ)
    (hS : StrictTest F) {ε : ℝ} (hε : 0<ε) :
    ∃ (a : ℝ) (K : ℕ) (σ : ℝ), 0<a ∧ 0<K ∧ 0<σ ∧ n/(2*(K:ℝ))+n*a<σ ∧
      (∀ j : ↥(retained (n:=n) K σ), ∃ G : SchwartzMap (Coordinates n) ℂ,
        StrictTest G ∧ ∀ x, G x = ∏ i, modulation (center K j.val i) (x i)*(Cutoffs.chi (a*x i):ℂ)) ∧
      weightedNorm (fun x => F x-(taper a x:ℂ)*quadrature K σ F x)<ε := by
  obtain ⟨_,b,hb,hs⟩ := (strictTest_iff_margin F).mp hS
  let σ := 2-b
  have hσ : 0<σ := sub_pos.mpr hb
  have hf : ∀ u∈Function.support (fourier F), bandwidth u≤2-σ := by
    intro u hu;exact (hs u (subset_tsupport _ hu)).trans_eq (by dsimp [σ];ring)
  obtain ⟨a,K,ha,hK,hm,h1,h2⟩ := cutoff_and_mesh F hσ hε hf
  have hterms := retained_strict_tensor (n:=n) (K:=K) ha hm
  refine ⟨a,K,σ,ha,hK,hσ,hm,hterms,?_⟩
  exact (tensor_error_split F ha hm).trans_lt (by linarith)
end Work2.Arithmetic
