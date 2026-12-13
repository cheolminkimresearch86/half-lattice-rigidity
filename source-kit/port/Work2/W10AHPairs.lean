module

public import Work2.W10AHWindow

@[expose] public section

/-! Ordinary and strong AH-Pairs in physical coordinates and their implications
for the density of exceptional unfolded consecutive gaps. -/
noncomputable section
open Filter Set
open scoped Topology
namespace Work2.W10

def inWindow (γ : ℕ→ℝ) (T : ℝ) (i j : ℕ) :=
  lowerCut T<γ i ∧ γ i≤T ∧ lowerCut T<γ j ∧ γ j≤T

def OrdinaryAHPairs (γ : ℕ→ℝ) := ∃ R : ℝ→ℝ,
  (∀ᶠ T : ℝ in atTop, 0<R T) ∧ (∃ A : ℝ, AntitoneOn R (Set.Ici A)) ∧
  Tendsto R atTop (𝓝 0) ∧ ∀ M : ℝ, 0<M → ∃ C : ℝ, 0≤C ∧ ∀ᶠ T : ℝ in atTop,
  ∀ i j : ℕ, inWindow γ T i j → |physical T (γ j) (γ i)|≤M →
    ∃ k : ℤ, |physical T (γ j) (γ i)-(k:ℝ)/2| ≤ (|(k:ℝ)|+1)*(C*R T)

def StrongAHPairs (γ : ℕ→ℝ) := ∃ R : ℝ→ℝ,
  (∀ᶠ T : ℝ in atTop, 0<R T) ∧ (∃ A : ℝ, AntitoneOn R (Set.Ici A)) ∧
  Tendsto (fun T => R T * Real.log T) atTop (𝓝 0) ∧
  ∀ M : ℝ, 0<M → ∃ C : ℝ, 0≤C ∧ ∀ᶠ T : ℝ in atTop,
  ∀ i j : ℕ, inWindow γ T i j → |γ j-γ i|≤M →
    ∃ k : ℤ, |(k:ℝ)|≤C*Real.log T ∧ |physical T (γ j) (γ i)-(k:ℝ)/2| ≤ (|(k:ℝ)|+1)*(C*R T)

theorem ordinary_of_strong {γ : ℕ→ℝ} (hs : StrongAHPairs γ) : OrdinaryAHPairs γ := by
  obtain ⟨R,hR,ha,ht,hs⟩ := hs
  refine ⟨R,hR,ha,?_,?_⟩
  · have hh := ht.mul (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
    simp only [mul_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    change R T * Real.log T * (Real.log T)⁻¹ = _
    field_simp [(Real.log_pos hT).ne']
  · intro M hM
    obtain ⟨C,hC,hh⟩ := hs 1 one_pos
    refine ⟨C,hC,?_⟩
    filter_upwards [hh,Real.tendsto_log_atTop.eventually (eventually_gt_atTop (2*Real.pi*M))] with T hT hl
    intro i j hw hp
    have hlog : 0<Real.log T := (by positivity : 0<2*Real.pi*M).trans hl
    rw [physical,abs_div,abs_mul,abs_of_pos hlog,abs_of_pos (by positivity : 0<2*Real.pi),
      div_le_iff₀ (by positivity : 0<2*Real.pi)] at hp
    have hgap : |γ j-γ i|≤1 := by
      by_contra! h
      linarith [mul_lt_mul_of_pos_right h hlog,mul_comm (2*Real.pi) M]
    obtain ⟨k,_,hk⟩ := hT i j hw hgap
    exact ⟨k,hk⟩

theorem ordinary_gap_condition (Y : Ordinates) (γ : ℕ→ℝ) (hγ : ∀ i,1≤γ i)
    (hu : ∀ i,Y.y i=phi (γ i)) (hAH : OrdinaryAHPairs γ) : Work2.Arithmetic.GapCondition Y := by
  obtain ⟨R,hR,_,hr,ah⟩ := hAH
  apply Y.gapCondition_of_no_late_defects
  intro M τ hM hτ
  let L := M+1
  let eps := min 1 (τ/2)
  have he : 0<eps := lt_min one_pos (half_pos hτ)
  obtain ⟨C,hC,hc⟩ := ah L (by dsimp [L];linarith)
  have hfour : Tendsto (fun t : ℝ => 4*t) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_id
  have ht := (hr.const_mul C).comp hfour
  simp only [mul_zero] at ht
  have ht' : ∀ᶠ t : ℝ in atTop, C*R (4*t) < min (1/4) (τ/(2*(4*L+2))) := by
    apply ht.eventually_lt_const
    dsimp [L]; positivity
  obtain ⟨A,hA⟩ := eventually_atTop.mp (((AH_window_approx hM he).and (hfour.eventually hc)).and
    (ht'.and (hfour.eventually hR)))
  let B := max 1 A
  refine ⟨phi B,?_⟩
  intro i j hi hj
  rw [hu i] at hi
  have hB : B<γ i := (phi_strict.lt_iff_lt (show B∈Set.Ici 1 from le_max_left 1 A) (hγ i)).mp hi
  obtain ⟨⟨hw,hh⟩,he',hp⟩ := hA (γ i) ((le_max_right 1 A).trans hB.le)
  rw [hu j,hu i] at hj ⊢
  obtain ⟨hiL,hjL,hiU,hjU,hd⟩ := hw (γ j) (hγ j) hj
  let x := physical (4*γ i) (γ j) (γ i)
  let y := phi (γ j)-phi (γ i)
  change |x-y|<eps at hd
  have hx : |x|≤L := by
    have hh := abs_sub_le x y 0
    simp only [sub_zero] at hh
    dsimp [L]
    linarith [show |y|≤M from hj, min_le_left 1 (τ/2)]
  obtain ⟨k,hk⟩ := hh i j ⟨hiL,hiU,hjL,hjU⟩ hx
  let e := C*R (4*γ i)
  have hnon : 0≤e := mul_nonneg hC hp.le
  have hsmall : e≤1/4 := he'.le.trans (min_le_left _ _)
  have hiK := Ordinates.bounded_AH_index x L e k hx hnon hsmall hk
  have hL : 0<2*(4*L+2) := by dsimp [L];linarith
  have hsmall' := (lt_div_iff₀ hL).mp (he'.trans_le (min_le_right _ _))
  change halfDist y<τ
  apply (halfDist_lt y τ).mpr
  refine ⟨k,?_⟩
  have hxy := abs_sub_le y x ((k:ℝ)/2)
  rw [abs_sub_comm y x] at hxy
  have hb := mul_le_mul_of_nonneg_right (add_le_add_left hiK 1) hnon
  change |x-(k:ℝ)/2| ≤ (|(k:ℝ)|+1)*e at hk
  change e*(2*(4*L+2)) < τ at hsmall'
  linarith [min_le_right 1 (τ/2)]

#print axioms ordinary_of_strong
#print axioms ordinary_gap_condition
end Work2.W10
