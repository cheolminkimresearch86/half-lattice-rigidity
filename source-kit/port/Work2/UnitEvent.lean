module

public import Work2.OccupationLaw

@[expose] public section

/-! The real invariant event in Corollary 2, defined on all configurations.
Countably many rational cuts distinguish residues modulo one. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Work2.Model.Config

def UnitSupported (C : Config) : Prop := ∃ u : ℝ, ∀ x, C.mult x ≠ 0 → ∃ j : ℤ, x = u+j

def residueBelow (q : ℚ) : Set ℝ := {x | Int.fract x < (q : ℝ)}

theorem unitSupported_iff_cuts (C : Config) : C.UnitSupported ↔
    ∀ q : ℚ, C.count (residueBelow q) = 0 ∨ C.count (residueBelow q)ᶜ = 0 := by
  classical
  constructor
  · rintro ⟨u,h⟩ q
    by_cases hq : Int.fract u < (q:ℝ)
    · right
      by_contra hn
      obtain ⟨x, hx, hm⟩ := (count_ne_zero_iff _ _).1 hn
      obtain ⟨j,rfl⟩ := h _ hm
      exact hx (by simpa [residueBelow] using hq)
    · left
      by_contra hn
      obtain ⟨x, hx, hm⟩ := (count_ne_zero_iff _ _).1 hn
      obtain ⟨j,rfl⟩ := h _ hm
      exact hq (by simpa [residueBelow] using hx)
  · intro h
    by_cases he : ∃ x, C.mult x ≠ 0
    · obtain ⟨y,hy⟩ := he
      refine ⟨y,fun x hx => ?_⟩
      have hn (x y : ℝ) (hx : C.mult x ≠ 0) (hy : C.mult y ≠ 0) :
          ¬ Int.fract x < Int.fract y := by
        intro hlt
        obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn hlt
        have h₃ := (count_ne_zero_iff C (residueBelow q)).2 ⟨x,h₁,hx⟩
        have h₄ := (count_ne_zero_iff C (residueBelow q)ᶜ).2 ⟨y,not_lt_of_ge h₂.le,hy⟩
        exact (h q).elim h₃ h₄
      have heq : Int.fract x = Int.fract y := le_antisymm (le_of_not_gt (hn y x hy hx))
          (le_of_not_gt (hn x y hx hy))
      obtain ⟨j,hj⟩ := Int.fract_eq_fract.1 heq
      exact ⟨j, by linarith⟩
    · exact ⟨0,fun x hx => (he ⟨x,hx⟩).elim⟩

theorem measurableSet_unitSupported : MeasurableSet {C : Config | C.UnitSupported} := by
  simp only [unitSupported_iff_cuts, setOf_forall, setOf_or]
  apply MeasurableSet.iInter
  intro q
  have hq : MeasurableSet (residueBelow q) := measurableSet_lt measurable_fract measurable_const
  exact ((measurable_count hq) (measurableSet_singleton 0)).union
    ((measurable_count hq.compl) (measurableSet_singleton 0))

theorem unitSupported_translate (C : Config) (t : ℝ) :
    (C.translate t).UnitSupported ↔ C.UnitSupported := by
  constructor
  · rintro ⟨u,h⟩
    refine ⟨u-t,fun x hx => ?_⟩
    have hm : (C.translate t).mult (x+t) ≠ 0 := by simpa [translate] using hx
    obtain ⟨j,hj⟩ := h _ hm
    exact ⟨j, by linarith⟩
  · rintro ⟨u,h⟩
    refine ⟨u+t,fun x hx => ?_⟩
    obtain ⟨j,hj⟩ := h (x-t) hx
    exact ⟨j,by linarith⟩

theorem unitSupported_iff_vacant (C : Config) (hc : C.LatticeSupported) :
    C.UnitSupported ↔ C.occupation ∈ Work2.Windows.vacant 1 ∪ Work2.Windows.vacant 0 := by
  classical
  obtain ⟨θ,hθ,hl⟩ := hc
  constructor
  · rintro ⟨u,h⟩
    by_cases he : ∃ j : ℤ, j%2 = 0 ∧ C.occupation j ≠ 0
    · left
      obtain ⟨i,hi,hm⟩ := he
      intro j hj
      by_contra hn
      rw [occupation_eq_mult C hθ hl] at hm hn
      obtain ⟨a,ha⟩ := h _ hm
      obtain ⟨b,hb⟩ := h _ hn
      have hab : (j:ℝ) - i = 2*((b:ℝ)-a) := by linarith
      have hij : j-i=2*(b-a) := by exact_mod_cast hab
      omega
    · right
      intro j hj
      exact not_not.mp (fun hn => he ⟨j,hj,hn⟩)
  · rintro (h | h)
    · refine ⟨θ,fun x hx => ?_⟩
      obtain ⟨j,rfl⟩ := hl x hx
      have hn : C.occupation j ≠ 0 := by rwa [occupation_eq_mult C hθ hl]
      have he : j%2 ≠ 1 := fun hj => hn (h j hj)
      have hdiv : j = 2*(j/2) := by omega
      have hcast : (j:ℝ) = 2*((j/2 : ℤ):ℝ) := by exact_mod_cast hdiv
      exact ⟨j/2, by linarith⟩
    · refine ⟨θ+1/2,fun x hx => ?_⟩
      obtain ⟨j,rfl⟩ := hl x hx
      have hn : C.occupation j ≠ 0 := by rwa [occupation_eq_mult C hθ hl]
      have he : j%2 ≠ 0 := fun hj => hn (h j hj)
      have hdiv : j = 2*(j/2)+1 := by omega
      have hcast : (j:ℝ) = 2*((j/2 : ℤ):ℝ)+1 := by exact_mod_cast hdiv
      exact ⟨j/2, by linarith⟩

end Work2.Model.Config
