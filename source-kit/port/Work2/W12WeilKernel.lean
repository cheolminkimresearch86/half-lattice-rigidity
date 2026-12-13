module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic

@[expose] public section

/-! Fourier normalization of the Zeta23 literature-form Weil formula. The
frequency variable of its compactly supported test is log n. -/
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace Work2.Arithmetic.Weil

/-- k(u) = (log T)⁻¹ G(u/log T) exp(-isu), with l = log T. -/
def kernel (G : ℝ→ℂ) (l s u : ℝ) : ℂ :=
  (l:ℂ)⁻¹ * (G (u/l) * Complex.exp ((-(s*u):ℝ)*Complex.I))

/-- Zeta23.paperFT, including its sign, without importing another Mathlib ABI. -/
def literatureTransform (k : ℝ→ℂ) (z : ℂ) : ℂ :=
  ∫ u : ℝ,k u*Complex.exp (Complex.I*z*(u:ℂ))

theorem kernel_smooth {G : ℝ→ℂ} (hG : ContDiff ℝ ∞ G) (l s : ℝ) :
    ContDiff ℝ 2 (kernel G l s) := by
  unfold kernel
  apply contDiff_const.mul
  apply ((hG.of_le (by exact WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))).comp (contDiff_id.div_const l)).mul
  apply ContDiff.cexp
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id).neg).mul contDiff_const

theorem kernel_band {G : ℝ→ℂ} {r l : ℝ} (hG : tsupport G⊆Icc (-r) r) (hl : 0<l) (s : ℝ) :
    tsupport (kernel G l s)⊆Icc (-(r*l)) (r*l) := by
  apply closure_minimal _ isClosed_Icc
  intro u hu
  have hm : G (u/l)≠0 := fun h => hu (by simp [kernel,h])
  obtain ⟨h₁,h₂⟩ := hG (subset_tsupport _ hm)
  exact ⟨by simpa [neg_mul] using (le_div_iff₀ hl).mp h₁, (div_le_iff₀ hl).mp h₂⟩

theorem kernel_compact {G : ℝ→ℂ} {r l : ℝ} (hG : tsupport G⊆Icc (-r) r) (hl : 0<l) (s : ℝ) :
    HasCompactSupport (kernel G l s) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (kernel_band hG hl s)

/-- Valid at all complex z, including the two poles and off-axis ordinates. -/
theorem transform_kernel (G : ℝ→ℂ) {l : ℝ} (hl : 0<l) (s : ℝ) (z : ℂ) :
    literatureTransform (kernel G l s) z =
      ∫ ξ : ℝ, Complex.exp ((l:ℂ)*Complex.I*(z-s)*ξ)*G ξ := by
  let f (ξ : ℝ) := Complex.exp ((l:ℂ)*Complex.I*(z-s)*ξ)*G ξ
  have he (u : ℝ) : kernel G l s u*Complex.exp (Complex.I*z*(u:ℂ)) = (l:ℂ)⁻¹*f (u/l) := by
    dsimp [kernel,f]
    rw [show (l:ℂ)⁻¹*(G (u/l)*Complex.exp ((-(s*u):ℝ)*Complex.I)) * Complex.exp (Complex.I*z*u) =
      (l:ℂ)⁻¹*((Complex.exp ((-(s*u):ℝ)*Complex.I)*Complex.exp (Complex.I*z*u))*G (u/l)) by ring,←Complex.exp_add]
    congr 3
    push_cast;field_simp [show (l:ℂ)≠0 by exact_mod_cast hl.ne'];ring
  simp_rw [literatureTransform,he,integral_const_mul,Measure.integral_comp_div f l,abs_of_pos hl,
    Complex.real_smul,←mul_assoc,inv_mul_cancel₀ (show (l:ℂ)≠0 by exact_mod_cast hl.ne'),one_mul]
  rfl

#print axioms transform_kernel
#print axioms kernel_compact
end Work2.Arithmetic.Weil
