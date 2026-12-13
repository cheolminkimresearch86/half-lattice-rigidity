module

public import Work2.W9SchwartzThreshold
meta import Work2.W9SchwartzThreshold  -- Interpreter support for the cutoff example.
public import Work2.W9EndpointThreshold
public import Work2.W8AllCertificates

@[expose] public section

/-! Effective assembly of a finite rational error budget, including uniform
sharp endpoint comparisons. Executable arithmetic operates on finite tags,
orders and rational coefficients. -/
noncomputable section
open Set
namespace Work2.Arithmetic
open W8

/-- A common natural threshold for numerical rows (order, endpoint
coefficient, signed-test threshold). The tolerance is split equally. -/
def certificateCutoffQ : List (ℕ×ℚ×ℕ) → ℚ → ℕ → ℕ
  | [], _, floorBound => max 2 floorBound
  | (n,D,N)::qs, e, floorBound =>
    max (max N (schwartzCutoffQ n D (e/2))) (certificateCutoffQ qs e floorBound)

theorem certificateFloor_le (rows : List (ℕ×ℚ×ℕ)) (e : ℚ) (b : ℕ) :
    max 2 b ≤ certificateCutoffQ rows e b := by
  induction rows with
  | nil => exact le_rfl
  | cons q qs ih => exact ih.trans (le_max_right _ _)

theorem certificateRow_le {q : ℕ×ℚ×ℕ} {rows : List (ℕ×ℚ×ℕ)} (hq : q∈rows) (e : ℚ) (b : ℕ) :
    max q.2.2 (schwartzCutoffQ q.1 q.2.1 (e/2)) ≤ certificateCutoffQ rows e b := by
  induction rows with
  | nil => simp at hq
  | cons a l ih =>
    rcases List.mem_cons.mp hq with rfl|ht
    · exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

theorem finite_cutoff_spec {ι : Type*} (tags : List ι) (probe : ι→StrictProbe)
    (D : ι→ℚ) (N : ι→ℕ) (e : ℚ) (he : 0<e) (h : normalizedCounting)
    (hD : ∀ i∈tags,0≤D i)
    (hr : ∀ i∈tags,∀ V : ℝ,1≤V →
      ‖perTest (probe i).test V-signedTest h (probe i).test V‖ ≤ (D i:ℝ)*(logFactor V)^(probe i).order/V)
    (hσ : ∀ i∈tags,∀ V : ℝ,(N i:ℝ)≤V →
      ‖signedTest h (probe i).test V-sineTest (probe i).test‖ ≤ (e:ℝ)/2)
    (C M s : ℚ) (hC : 0≤C) (hM : 0≤M) (hs : 0<s)
    (hg : ∀ u : ℝ, (((ordinates h).signedClosed u (u+1)).card:ℝ)≤(C:ℝ)*(1+Real.log (2+|u|)))
    {V : ℝ} (hV : (certificateCutoffQ (tags.map (fun i => ((probe i).order,D i,N i))) e (endpointCutoffQ C M s):ℝ) ≤ V) :
    (∀ i∈tags,‖perTest (probe i).test V-sineTest (probe i).test‖ ≤ (e:ℝ)) ∧
    (∀ B : Set ℝ, MeasurableSet B → (∀ x∈B,|x|≤(M:ℝ)) →
      |periodicIntensity V B-((ordinates h).trueCount V M B:ℝ)/V|≤(s:ℝ)) := by
  let rows := tags.map (fun i => ((probe i).order,D i,N i))
  let b := endpointCutoffQ C M s
  have hcut : (certificateCutoffQ rows e b:ℝ) ≤ V := hV
  have hb := certificateFloor_le rows e b
  have hba : (b:ℝ)≤V := (Nat.cast_le.mpr ((le_max_right _ _).trans hb)).trans hcut
  have htwo : (2:ℝ)≤V := by
    have hh : (2:ℕ)≤certificateCutoffQ rows e b := (le_max_left _ _).trans hb
    exact (by exact_mod_cast hh : (2:ℝ)≤(certificateCutoffQ rows e b:ℝ)).trans hcut
  refine ⟨?_,fun B hB hx => endpoint_cutoff_spec h C M s hC hM hs hg hba B hB hx⟩
  intro i hi
  have H := certificateRow_le (List.mem_map.mpr ⟨i,hi,rfl⟩ : ((probe i).order,D i,N i)∈rows) e b
  have h1 := (Nat.cast_le.mpr ((le_max_left _ _).trans H)).trans hcut
  have h2 := (Nat.cast_le.mpr ((le_max_right _ _).trans H)).trans hcut
  have hβ := (hr i hi V (by linarith)).trans (schwartz_cutoff_spec _ _ (e/2) (hD i hi) (by positivity) h2)
  have hγ := hσ i hi V h1
  push_cast at hβ
  apply (norm_sub_le_norm_sub_add_norm_sub _ (signedTest h (probe i).test V) _).trans
  linarith

#eval certificateCutoffQ [(4,1,90),(2,2,8000)] (1/10) 40
#print axioms finite_cutoff_spec
end Work2.Arithmetic
