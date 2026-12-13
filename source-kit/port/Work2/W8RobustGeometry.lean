module

public import Work2.W8RobustWindow
public import Work2.W8Positive

@[expose] public section

/-! The measurable local events are exactly the corresponding pair tests on
the window's occurrence labels. The alignment lower bound uses a summable
nonnegative weight on every occurrence, including those outside the window. -/
noncomputable section
open MeasureTheory Set ComplexConjugate
namespace Work2.W8
open Model

def windowLabel (C : Config) (R : ℝ) := {a : C.Label // a.1 ∈ closedWindow R}
def windowPos {C : Config} {R : ℝ} (a : windowLabel C R) : ℝ := a.1.1

theorem no_bad_iff (C : Config) (R : ℝ) (B : Set ℝ) :
    C ∉ badWindow R B ↔ ∀ a b : windowLabel C R, a ≠ b → windowPos a-windowPos b ∉ B := by
  constructor
  · intro hn a b hab hin
    apply hn
    let l : Fin 2 ↪ C.Label := ⟨![b.1,a.1],by
      intro i j h
      fin_cases i <;> fin_cases j <;> try rfl
      · exact False.elim (hab (Subtype.ext h.symm))
      · exact False.elim (hab (Subtype.ext h))⟩
    exact ⟨l,b.2,by change b.1.1+(a.1.1-b.1.1) ∈ closedWindow R; simpa only [add_sub_cancel] using! a.2,hin⟩
  · rintro h ⟨l,ha,hb,hf⟩
    change (l 0).1+((l 1).1-(l 0).1) ∈ closedWindow R at hb
    rw [add_sub_cancel] at hb
    exact h ⟨l 1,hb⟩ ⟨l 0,ha⟩ (fun e => (by decide : (1:Fin 2)≠0) (l.injective (congrArg Subtype.val e))) hf

theorem localGood_iff (C : Config) (R : ℝ) {δ : ℝ} (hp : 0<δ) :
    C ∈ localGood R δ ↔ windowGood (@windowPos C R) δ := by
  change C ∉ badWindow R _ ↔ _
  rw [no_bad_iff]
  constructor
  · intro h a b
    by_cases e : a=b
    · subst b; exact ⟨0,by simpa using! hp⟩
    · exact Classical.not_not.mp (h a b e)
  · exact fun h a b _ hn => hn (h a b)

theorem localAligned_iff (C : Config) (R : ℝ) {δ : ℝ} (hp : 0<δ) :
    C ∈ localAligned R δ ↔ ∀ a b : windowLabel C R, closeInteger δ (windowPos a-windowPos b) := by
  change C ∉ badWindow R _ ↔ _
  rw [no_bad_iff]
  constructor
  · intro h a b
    by_cases e : a=b
    · subst b; exact ⟨0,by simpa using! hp⟩
    · exact Classical.not_not.mp (h a b e)
  · exact fun h a b _ hn => hn (h a b)

/-- The actual set difference between good and aligned configurations
provides the third distinct occurrence for every near pair in the window. -/
theorem mixed_configuration_witness (C : Config) {R δ : ℝ} (hR : 0<R) (hδ : 0<δ)
    (hd : δ≤1/16) (hC : C ∈ localGood R δ \ localAligned R δ)
    (a b : windowLabel C R) (hab : a≠b) (hn : |windowPos a-windowPos b| < δ) :
    ∃ c : windowLabel C R, a ≠ c ∧ b ≠ c ∧ 1/(320*R^2) <
      sineKernel (windowPos a-windowPos b) * sineKernel (windowPos c-windowPos a) *
        sineKernel (windowPos c-windowPos b) := by
  obtain ⟨k,hk⟩ := exists_window_snapping (@windowPos C R) a hd ((localGood_iff C R hδ).mp hC.1)
  apply mixed_window_third (@windowPos C R) hR hd (fun l => l.2) k hk _ a b hab hn
  intro he
  apply hC.2 ((localAligned_iff C R hδ).2 ?_)
  intro i j
  obtain ⟨z,hz⟩ := Int.even_iff.mpr (he i j)
  refine ⟨z,?_⟩
  have hh := hk i j
  rw [hz, Int.cast_add] at hh
  linarith only [show |windowPos i-windowPos j-((z:ℝ)+z)/2| = |windowPos i-windowPos j-z| by congr 1; ring, hh]

private theorem aligned_cos {x δ : ℝ} (hd : δ ≤ 1/16) (hx : closeInteger δ x) :
    1-2*Real.pi*δ ≤ (modulation 1 x).re := by
  obtain ⟨k,hk⟩ := hx
  let z := 2*Real.pi*(x-k)
  have hzb : |z| ≤ 2*Real.pi*δ := by
    dsimp [z]; rw [abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)]; gcongr
  have hs : |z| ≤ 2 := by nlinarith [mul_le_mul_of_nonneg_left hd (show 0≤2*Real.pi by positivity),Real.pi_lt_four]
  have hcos := Real.one_sub_sq_div_two_le_cos (x:=z)
  have hcos' : Real.cos z = Real.cos (2*Real.pi*x) := by
    rw [show z=2*Real.pi*x-k*(2*Real.pi) by dsimp [z]; ring,Real.cos_sub_int_mul_two_pi]
  rw [hcos'] at hcos
  simp only [modulation,mul_one,Complex.exp_ofReal_mul_I_re]
  nlinarith [mul_le_mul_of_nonneg_right hs (abs_nonneg z),sq_abs z]

open Classical
/-- The mass deficit in an aligned window for any absolutely summable
nonnegative occurrence weights, with no restriction outside the window. -/
theorem aligned_phase_mass (C : Config) {R δ : ℝ} (hd : δ≤1/16) (hp : 0<δ)
    (hC : C ∈ localAligned R δ) (w : C.Label → ℝ) (hw : ∀ a, 0≤w a) (hs : Summable w) :
    (1-2*Real.pi*δ)*(∑' a, w a) - 2*(∑' a : C.Label, if a.1 ∈ closedWindow R then 0 else w a)
      ≤ ‖∑' a : C.Label, (w a:ℂ)*modulation 1 a.1‖ := by
  classical
  let out := fun a : C.Label => if a.1 ∈ closedWindow R then 0 else w a
  have hO : Summable out := hs.of_nonneg_of_le (fun a => by dsimp [out]; split_ifs <;> simp [hw]) (fun a => by dsimp [out]; split_ifs <;> simp [hw])
  obtain ⟨θ,hθ⟩ : ∃ θ : ℝ, ∀ a : C.Label, a.1 ∈ closedWindow R → closeInteger δ (a.1-θ) := by
    by_cases h : Nonempty (windowLabel C R)
    · obtain ⟨b⟩ := h
      exact ⟨windowPos b,fun a ha => (localAligned_iff C R hp).mp hC ⟨a,ha⟩ b⟩
    · exact ⟨0,fun a ha => False.elim (h ⟨⟨a,ha⟩⟩)⟩
  let Z (a : C.Label) := (w a:ℂ)*modulation 1 a.1
  have hZ : Summable Z := .of_norm (by simpa [Z,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw _)] using! hs)
  let U := conj (modulation 1 θ)
  have hU : ‖U‖=1 := by simp [U]
  have hUZ : Summable (fun a => U*Z a) := hZ.mul_left _
  calc
    _ = ∑' a, ((1-2*Real.pi*δ)*w a-2*out a) := by rw [Summable.tsum_sub (hs.mul_left _) (hO.mul_left _),tsum_mul_left,tsum_mul_left]
    _ ≤ ∑' a, (U*Z a).re := by
      apply Summable.tsum_le_tsum _ ((hs.mul_left _).sub (hO.mul_left _)) (Complex.reCLM.summable hUZ)
      intro a
      have hre : (U*Z a).re = w a*(modulation 1 (a.1-θ)).re := by
        rw [show U*Z a = (w a:ℂ)*(conj (modulation 1 θ)*modulation 1 a.1) by dsimp [Z,U]; ring,modulation_product,Complex.re_ofReal_mul]
      change _ ≤ (U*Z a).re
      rw [hre]
      by_cases ha : a.1 ∈ closedWindow R
      · simpa [out,ha,mul_comm] using! mul_le_mul_of_nonneg_right (aligned_cos hd (hθ a ha)) (hw a)
      · have hr := (abs_le.mp (Complex.abs_re_le_norm (modulation 1 (a.1-θ)))).1
        rw [norm_modulation] at hr
        simp only [out,if_neg ha]
        nlinarith [mul_le_mul_of_nonneg_left hr (hw a), mul_nonneg (show 0≤2*Real.pi*δ by positivity) (hw a)]
    _ = (U*∑' a, Z a).re := by rw [←Complex.re_tsum hUZ,tsum_mul_left]
    _ ≤ _ := by simpa [norm_mul,hU] using! Complex.re_le_norm (U*∑' a, Z a)

#print axioms mixed_configuration_witness
#print axioms aligned_phase_mass
end Work2.W8
