module
public import Work2.W13SineRotation
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.Finset.Basic
@[expose] public section
noncomputable section
open Finset
namespace Work2.Arithmetic

def lastGain (v : List ℝ) : ℝ := prefixPeak v-prefixPeak v.dropLast

theorem rotationGains_sum (xs ys : List ℝ) :
    rotationGains xs ys = ∑ i ∈ range xs.length,lastGain ((xs++ys).rotate (i+1)) := by
  induction xs generalizing ys with
  | nil => simp [rotationGains]
  | cons a xs ih =>
    rw [rotationGains,ih]
    simp only [List.length_cons,List.cons_append,List.rotate_cons_succ]
    rw [sum_range_succ']
    simp [lastGain,List.append_assoc,add_comm]

def rotatePrefix {α : Type*} (k j : ℕ) (v : List α) : List α := (v.take k).rotate j ++ v.drop k

theorem rotatePrefix_perm {α : Type*} (k j : ℕ) (v : List α) :
    (rotatePrefix k j v).Perm v := by
  simpa only [rotatePrefix,List.take_append_drop] using ((v.take k).rotate_perm j).append_right (v.drop k)

theorem rotatePrefix_take {α : Type*} {v : List α} {k : ℕ} (hk : k≤v.length) (j : ℕ) :
    (rotatePrefix k j v).take k = (v.take k).rotate j := by
  have h : ((v.take k).rotate j).length=k := by simp [Nat.min_eq_left hk]
  unfold rotatePrefix
  conv_lhs => arg 1; rw [←h]
  exact List.take_left

theorem rotatePrefix_inv {α : Type*} {v : List α} {k : ℕ} (hk : k≤v.length) {i j : ℕ}
    (hij : i+j=k) : rotatePrefix k j (rotatePrefix k i v) = v := by
  have h : ((v.take k).rotate i).length=k := by simp [Nat.min_eq_left hk]
  have hd : (rotatePrefix k i v).drop k = v.drop k := by
    unfold rotatePrefix
    conv_lhs => arg 1; rw [←h]
    exact List.drop_left
  rw [rotatePrefix,rotatePrefix_take hk,hd,List.rotate_rotate,hij]
  have hl : (v.take k).length=k := by simp [Nat.min_eq_left hk]
  have H := List.rotate_length (v.take k)
  rw [hl] at H
  rw [H,List.take_append_drop]

theorem sum_rotatePrefix {α : Type*} [DecidableEq α] (v : List α) (F : List α → ℝ)
    {k j : ℕ} (hk : k≤v.length) (hj : j≤k) :
    ∑ p ∈ v.permutations.toFinset,F (rotatePrefix k j p) = ∑ p ∈ v.permutations.toFinset,F p := by
  apply sum_nbij' (rotatePrefix k j) (rotatePrefix k (k-j))
  · intro p hp
    simp only [List.mem_toFinset,List.mem_permutations] at hp ⊢
    exact (rotatePrefix_perm _ _ _).trans hp
  · intro p hp
    simp only [List.mem_toFinset,List.mem_permutations] at hp ⊢
    exact (rotatePrefix_perm _ _ _).trans hp
  · intro p hp
    rw [List.mem_toFinset,List.mem_permutations] at hp
    exact rotatePrefix_inv (hk.trans_eq hp.length_eq.symm) (by omega)
  · intro p hp
    rw [List.mem_toFinset,List.mem_permutations] at hp
    exact rotatePrefix_inv (hk.trans_eq hp.length_eq.symm) (by omega)
  · intro p hp; rfl

theorem sine_permutation_gain {α : Type*} [DecidableEq α] (v : List α) (f : α→ℝ)
    {k : ℕ} (hk : k≤v.length) :
    ∑ p ∈ v.permutations.toFinset, max 0 (((p.take k).map f).sum) =
      (k:ℝ) * ∑ p ∈ v.permutations.toFinset, lastGain ((p.take k).map f) := by
  let S := v.permutations.toFinset
  have len (p) (hp : p ∈ S) : k≤p.length :=
    hk.trans_eq (List.mem_permutations.mp (List.mem_toFinset.mp hp)).length_eq.symm
  have expand (p) (hp : p ∈ S) :
      max 0 (((p.take k).map f).sum) =
        ∑ i ∈ range k,lastGain ((((p.take k).rotate (i+1)).map f)) := by
    rw [←sine_cycle_maximum_identity,rotationGains_sum]
    simp only [List.append_nil,List.length_map,List.length_take,Nat.min_eq_left (len p hp),List.map_rotate]
  calc
    _ = ∑ p ∈ S, ∑ i ∈ range k,lastGain ((((p.take k).rotate (i+1)).map f)) := sum_congr rfl expand
    _ = ∑ i ∈ range k, ∑ p ∈ S,lastGain ((((p.take k).rotate (i+1)).map f)) := sum_comm
    _ = ∑ _i ∈ range k, ∑ p ∈ S,lastGain ((p.take k).map f) := by
      apply sum_congr rfl
      intro i hi
      have h := sum_rotatePrefix v (fun p => lastGain ((p.take k).map f)) hk (show i+1≤k from mem_range.mp hi)
      refine (sum_congr rfl (fun p hp => ?_)).trans h
      rw [rotatePrefix_take (len p hp)]
    _ = _ := by simp [S]

/-- Hunt-Dyson for permuted increments, with positions distinguished by labels. -/
theorem sine_hunt_dyson {α : Type*} [DecidableEq α] (v : List α) (f : α→ℝ)
    {k : ℕ} (hk : k≤v.length) :
    (∑ p ∈ v.permutations.toFinset,prefixPeak ((p.take k).map f)) =
    ∑ i ∈ range k,(∑ p ∈ v.permutations.toFinset, max 0 (((p.take (i+1)).map f).sum)) / (i+1:ℕ) := by
  induction k with
  | zero => simp [prefixPeak]
  | succ k ih =>
    have G := sine_permutation_gain v f hk
    have H (p : List α) (hp : p ∈ v.permutations.toFinset) :
        lastGain ((p.take (k+1)).map f) =
          prefixPeak ((p.take (k+1)).map f)-prefixPeak ((p.take k).map f) := by
      have hlen := (List.mem_permutations.mp (List.mem_toFinset.mp hp)).length_eq
      have hkp : k+1≤p.length := hk.trans_eq hlen.symm
      rw [lastGain,←List.map_dropLast,List.dropLast_take hkp]
      simp
    rw [sum_congr rfl H,sum_sub_distrib] at G
    rw [sum_range_succ,←ih (by omega),G]
    have hp : (0:ℝ)<(k+1:ℕ) := by positivity
    field_simp [hp.ne']; ring

#print axioms sine_hunt_dyson
end Work2.Arithmetic
