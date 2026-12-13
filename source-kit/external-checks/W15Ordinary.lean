module

public import W15Height
public import W15Moment
public import W15SmoothRemoval
public import W15PrimeRate

@[expose] public section

/-! Effective ordinary statistics at fixed physical scale. The proof
uses the independent eighth moment only for norms. No frequency doubling
is used in the prime approximation for the actual tensor. -/
open Finset MeasureTheory Set
open scoped FourierTransform
namespace Work2.Arithmetic.CountBridge
open Rate
set_option maxHeartbeats 1400000

theorem effective_smoothed_ordinary
    (rh : RiemannHypothesis) {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    (hn : Fintype.card A ≤ 4) (b : A → ℝ) (g : A → SchwartzMap ℝ ℂ)
    {K Δ η : ℚ} (hk : 1≤K) (hd : Δ<2) (hb : ∀ i,0≤b i)
    (hband : (∑ i,b i) ≤ (Δ:ℝ))
    (hs : ∀ i,tsupport (𝓕 (g i : ℝ → ℂ)) ⊆ Icc (-b i) (b i))
    (hg : ∀ i x, ‖g i x‖ ≤ (K:ℝ)/(1+|x|)^4)
    (hp : 0<(η:ℝ)) (hu : (η:ℝ)≤1/4) {T : ℝ} (hT : (3:ℝ)^8≤T) :
    let w := EffectiveCutoff.weight hp
    let h := actual_normalizedCounting rh
    ‖(T:ℂ)⁻¹ * (∫ x : ℝ, w (x/T) * ∏ i,physicalZeroStatistic h (g i) x T)
      - sineOrdinaryFrequencyMoment (fun i => ∫ y,g i y) (fun i => 𝓕 (g i : ℝ→ℂ)) *
        (∫ y : ℝ,w y)‖ ≤ (logCost K momentBoundQ:ℝ)/Real.log T + (offCost K Δ η:ℝ)/T := by
  let h := actual_normalizedCounting rh
  have hcard : 1 ≤ Fintype.card A := Fintype.card_pos
  have hK : 1 ≤ (K:ℝ) := by exact_mod_cast hk
  have hk' := zero_le_one.trans hK
  obtain ⟨ht,hl⟩ := large_height hT
  have hi (i : A) : b i ≤ 2 :=
    (single_le_sum (s:=Finset.univ) (f:=b) (fun j _ => hb j) (mem_univ i)).trans
      (hband.trans (by exact_mod_cast hd.le))
  have hm := effective_physical_moment rh hcard (by omega) hT
  have h1 := physical_transfer h g b hs hk momentBoundQ_one hn hg ht hl hm
    (fun s hst i => effective_weil rh (g i) hk' (hg i) (hi i) (hs i) hT ⟨hst.1.le,hst.2⟩)
    (EffectiveCutoff.smooth hp).continuous (EffectiveCutoff.compact hp)
    (EffectiveCutoff.supported hp) (EffectiveCutoff.norm_le hp)
  have h2 := prime_ordinary_rate hn ht hl b g
    (by linarith : 1≤2*K) (by linarith : 1≤16*K) hd hband hb hs
    (fun i x => by push_cast; exact effective_fourier _ hk' (hg i) x)
    (fun i x => by push_cast; exact effective_deriv_fourier _ hk' (hg i) x)
    (EffectiveCutoff.smooth hp) (EffectiveCutoff.compact hp)
    (EffectiveCutoff.mass_norm hp hu) (EffectiveCutoff.jet_bound hp (integrationDepth Δ))
  dsimp only
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  rw [←add_assoc,←add_div,logCost,Rat.cast_add]
  rfl

theorem effective_ordinary_error
    (rh : RiemannHypothesis) {K Δ τ : ℚ} (hk : 1≤K) (hd : Δ<2)
    (hτ : 0<τ) {T : ℝ} (ht : (ordinaryFloor K momentBoundQ Δ τ:ℝ)≤T) :
    OrdinaryTolerance (actual_normalizedCounting rh) (Δ:ℝ) (K:ℝ) (τ:ℝ) T := by
  obtain ⟨hT,hL,hB⟩ := height_spec hτ ht
  obtain ⟨ht',_⟩ := large_height hT
  obtain ⟨ha,he,hu,hα,hη⟩ := schedule hk momentBoundQ_one hτ
  intro A _ _ _ hn b g hb hband hs _ hg
  have hcard : 1≤Fintype.card A := Fintype.card_pos
  have hK : 1≤(K:ℝ) := by exact_mod_cast hk
  have hM : 1≤(momentBoundQ:ℝ) := by exact_mod_cast momentBoundQ_one
  let h := actual_normalizedCounting rh
  let v := fun x => ∏ i,physicalZeroStatistic h (g i) x T
  let z := sineOrdinaryFrequencyMoment (fun i => ∫ y,g i y) (fun i => 𝓕 (g i : ℝ→ℂ))
  have hx := physical_average_bound h g hK hM hn hg ht'
    (effective_physical_moment rh hcard (by omega) hT)
  obtain ⟨hi,hb'⟩ := explicit_product_square h g hK hM hn hg ht'
    (effective_physical_moment rh (by omega) (by omega) hT)
  have hh := EffectiveCutoff.cutoff_error he hu (zero_lt_one.trans ht') ha v z
    (integrable_physical_product h g ht') hi hb'
  have hsm := effective_smoothed_ordinary rh hn b g hk hd hb hband hs hg he hu hT
  exact absorb he.le hu (by exact_mod_cast hτ : 0<(τ:ℝ)) hx hh (hsm.trans (add_le_add hL hB)) hα hη

#print axioms effective_smoothed_ordinary
#print axioms effective_ordinary_error
end Work2.Arithmetic.CountBridge
