import Work2.W12SignedPartition
import Zeta23.ZetaReflect

/-! A native signed enumeration of the true Zeta23 carrier retaining every copy of a multiple zero. -/
noncomputable section
open Complex
open scoped ComplexConjugate
namespace Work2.Arithmetic.Weil.Native

abbrev StripZero := {z : ℂ // Zeta23.IsNontrivialZero z}
abbrev ZetaLab := Σ z : StripZero, Fin (Zeta23.zeroMult z)
def zetaHeight (p : ZetaLab) : ℝ := p.1.val.im
abbrev PositiveZetaLab := {p : ZetaLab // 0 < zetaHeight p}
abbrev PhysicalSigned := Bool × PositiveZetaLab

private theorem away (z : StripZero) : z.val ≠ 1 := by
  have hz : Zeta23.IsNontrivialZero z := z.property
  intro he
  have hr := hz.2.2
  simp [he] at hr

private def conjugateZero (z : StripZero) : StripZero :=
  ⟨conj z.val,by
    have hz : Zeta23.IsNontrivialZero z := z.property
    change Zeta23.IsNontrivialZero (conj z.val)
    refine ⟨?_,by simpa using hz.2.1,by simpa using hz.2.2⟩
    rw [Zeta23.riemannZeta_conj (away z),hz.1,map_zero]⟩

private theorem conjugate_mult (z : StripZero) :
    Zeta23.zeroMult (conjugateZero z) = Zeta23.zeroMult z :=
  congrArg ENat.toNat (Zeta23.analyticOrderAt_zeta_conj (away z))

private def conjugateLab (p : ZetaLab) : ZetaLab :=
  ⟨conjugateZero p.1,Fin.cast (conjugate_mult p.1).symm p.2⟩

private theorem conjugate_twice : Function.Involutive conjugateLab := by
  intro p
  have hz : conjugateZero (conjugateZero p.1) = p.1 := Subtype.ext (Complex.conj_conj _)
  apply Sigma.ext hz
  exact (Fin.heq_ext_iff (congrArg (fun z : StripZero => Zeta23.zeroMult z.val) hz)).mpr rfl

private theorem conjugate_height (p : ZetaLab) : zetaHeight (conjugateLab p) = -zetaHeight p :=
  Complex.conj_im _

private theorem noncentral (hc : riemannZeta (1/2:ℂ)≠0) (rh : RiemannHypothesis) (p : ZetaLab) : zetaHeight p≠0 := by
  have hz : Zeta23.IsNontrivialZero p.1.val := p.1.property
  have hr := Zeta23.RH_implies_on_line rh hz
  intro he
  change p.1.val.im=0 at he
  have eq : p.1.val=(1/2:ℂ) := Complex.ext (by simpa using hr) (by simpa using he)
  exact hc ((congrArg riemannZeta eq).symm.trans hz.1)

def signedPositiveCopies (hc : riemannZeta (1/2:ℂ)≠0) (rh : RiemannHypothesis) : PhysicalSigned ≃ ZetaLab :=
  signedPartition zetaHeight conjugateLab conjugate_twice conjugate_height (noncentral hc rh)

theorem signedPositiveCopies_height (hc : riemannZeta (1/2:ℂ)≠0) (rh : RiemannHypothesis) (p : PhysicalSigned) :
    zetaHeight (signedPositiveCopies hc rh p) =
      if p.1 then zetaHeight p.2.val else -zetaHeight p.2.val :=
  signedPartition_height _ _ _ _ _ _

#print axioms signedPositiveCopies
#print axioms signedPositiveCopies_height
end Work2.Arithmetic.Weil.Native
