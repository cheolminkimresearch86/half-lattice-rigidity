module

public import Work2.PeriodicZeta
public import Work2.W9CellWeights
public import Work2.W10ZetaOrder

@[expose] public section

/-! Every unit cell in a long period intersects at most three adjacent copies
of the base list. Each copy injects into a genuine signed unit cell. -/
noncomputable section
open Finset Set Classical
namespace Work2.Arithmetic
open W10

def baseIndex (h : normalizedCounting) (V : ℝ) :
    Fin (Fintype.card (BaseLabel V)) ≃ ↥((ordinates h).prefixSites V) :=
  (Fintype.equivFin _).symm.trans (prefixEquiv h V).symm

theorem baseIndex_location (h : normalizedCounting) (V : ℝ) (i) :
    (ordinates h).y (baseIndex h V i).val = baseLocations V i :=
  congrArg (fun b : BaseLabel V => unfolded b.1.val)
    ((prefixEquiv h V).apply_symm_apply ((Fintype.equivFin _).symm i))

def repeatedLocation (V : ℝ) (p : Fin (Fintype.card (BaseLabel V))×ℤ) :=
  baseLocations V p.1 + (p.2:ℝ)*V

theorem periodic_cell_budget (h : normalizedCounting) {C V : ℝ} (hC : 0≤C) (hV : 1≤V)
    (hg : ∀ x : ℝ, (((ordinates h).signedClosed x (x+1)).card:ℝ)≤C*(1+Real.log (2+|x|)))
    (u : ℝ) :
    CellBudget (fun p => repeatedLocation V p-u) (3*C*(1+Real.log (2+V))) := by
  classical
  intro j S hS
  let a := u+(j:ℝ)
  let m := ⌊a/V⌋
  let K := Finset.Icc (m-1) (m+1)
  let Y := ordinates h
  have hv : 0<V := by linarith
  have hr (p) (hp : p∈S) : a≤repeatedLocation V p ∧ repeatedLocation V p≤a+1 := by
    obtain ⟨hl,hh⟩ := hS p hp
    dsimp only at hl hh
    dsimp [a];constructor <;> linarith
  have hmap : Set.MapsTo Prod.snd (S:Set (Fin (Fintype.card (BaseLabel V))×ℤ)) (K:Set ℤ) := by
    intro p hp
    have ha := hr p hp
    have hy := baseLocation_mem V p.1
    have hm : (m:ℝ)≤a/V := Int.floor_le _
    have hm' : a/V < (m:ℝ)+1 := Int.lt_floor_add_one _
    have hmlo := (le_div_iff₀ hv).mp hm
    have hmhi := (div_lt_iff₀ hv).mp hm'
    have h1 : (m:ℝ)-1 ≤ (p.2:ℝ) := by
      refine le_of_mul_le_mul_right ?_ hv
      unfold repeatedLocation at ha
      linarith [ha.1,hy.2]
    have h2 : p.2≤m+1 := by
      by_contra! hh
      have hh' : (m:ℝ)+2 ≤ (p.2:ℝ) := by exact_mod_cast (show m+2≤p.2 by omega)
      unfold repeatedLocation at ha
      nlinarith [mul_le_mul_of_nonneg_right hh' hv.le,ha.2,hy.1]
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h1,h2⟩
  have slice (k : ℤ) : ((S.filter (fun p => p.2=k)).card:ℝ) ≤ C*(1+Real.log (2+V)) := by
    let T := S.filter (fun p => p.2=k)
    by_cases ht : T.Nonempty
    · obtain ⟨p,hp⟩ := ht
      have hm (p) (hp : p∈T) :
          a-(k:ℝ)*V≤baseLocations V p.1 ∧ baseLocations V p.1≤a-(k:ℝ)*V+1 := by
        obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
        have h := hr p hp
        unfold repeatedLocation at h
        rw [he] at h
        constructor <;> linarith [h.1,h.2]
      have hc : T.card ≤ (Y.signedClosed (a-(k:ℝ)*V) (a-(k:ℝ)*V+1)).card := by
        apply Finset.card_le_card_of_injOn (fun p => (true,(baseIndex h V p.1).val))
        · intro p hp
          apply (Y.mem_signedClosed _ _ _).mpr
          change _≤(ordinates h).y (baseIndex h V p.1).val ∧ (ordinates h).y (baseIndex h V p.1).val≤_
          rw [baseIndex_location]
          exact hm p hp
        · rintro q hq r hr' he
          apply Prod.ext
          · exact (baseIndex h V).injective (Subtype.ext (congrArg Prod.snd he))
          · exact (Finset.mem_filter.mp hq).2.trans (Finset.mem_filter.mp hr').2.symm
      have hy := baseLocation_mem V p.1
      have ha := hm p hp
      have hao : |a-(k:ℝ)*V|≤V := abs_le.mpr ⟨by linarith [ha.2,hy.1],by linarith [ha.1,hy.2]⟩
      exact (Nat.cast_le.mpr hc).trans ((hg _).trans
        (mul_le_mul_of_nonneg_left (add_le_add_right (Real.log_le_log (by positivity) (add_le_add_right hao 2)) 1) hC))
    · change (T.card:ℝ)≤_
      rw [Finset.not_nonempty_iff_eq_empty.mp ht,Finset.card_empty,Nat.cast_zero]
      have := Real.log_nonneg (by linarith : 1≤2+V)
      positivity
  have hcard := Finset.card_eq_sum_card_fiberwise hmap
  rw [hcard,Nat.cast_sum]
  calc _ ≤ ∑ _k ∈ K,C*(1+Real.log (2+V)) := Finset.sum_le_sum (fun k _ => slice k)
       _ = 3*C*(1+Real.log (2+V)) := by
         have hk : K.card=3 := by simp [K,Int.card_Icc];omega
         simp [hk];ring
       _ ≤ _ := by
         have := Real.log_nonneg (by linarith : 1≤2+V)
         nlinarith [mul_nonneg (show 0≤3*C*(1+Real.log (2+V)) by positivity) (abs_nonneg (j:ℝ))]

#print axioms periodic_cell_budget
end Work2.Arithmetic
