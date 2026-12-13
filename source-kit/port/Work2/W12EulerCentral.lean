module

public import Zeta23.FromPNTPlus.ZetaBounds
public import Mathlib.Tactic

@[expose] public section
/-! The midpoint of the critical strip has nonvanishing zeta value. -/
noncomputable section
open Complex Set MeasureTheory
namespace Work2.Arithmetic.Weil

theorem central_nonzero_by_zeta23 : riemannZeta (1/2 : ℂ) ≠ 0 := by
  let s : ℂ := 1/2
  have hσ : 0 < s.re := by norm_num [s]
  have hs : s ≠ 1 := by norm_num [s]
  have hs0 : s ≠ 0 := by norm_num [s]
  let J := ∫ x in Ioi (1 : ℝ), ((⌊x⌋ : ℂ) + 1/2 - x) / (x : ℂ)^(s+1)
  have hint := ZetaBnd_aux1b 1 le_rfl (σ := s.re) (t := s.im) hσ
  rw [Complex.re_add_im] at hint
  have hJ : ‖J‖ ≤ 2 := by simpa [J,s] using hint
  have hid := Zeta0EqZeta (N := 1) one_pos hσ hs
  simp only [riemannZeta0,Finset.sum_range_succ,Finset.sum_range_zero,Nat.cast_zero,
    Complex.zero_cpow hs0,Nat.cast_one,Complex.one_cpow,div_one,div_zero,zero_add] at hid
  change (1:ℂ) + -1/(1-s) + -1/2 + s*J = riemannZeta s at hid
  intro hz
  change riemannZeta s=0 at hz
  rw [hz] at hid
  norm_num [s] at hid
  have hsJ : J = 3 := by linear_combination 2 * hid
  rw [hsJ] at hJ
  norm_num at hJ

#print axioms central_nonzero_by_zeta23
end Work2.Arithmetic.Weil
