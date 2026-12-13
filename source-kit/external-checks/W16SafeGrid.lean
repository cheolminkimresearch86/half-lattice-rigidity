module

public import W16SafeN

@[expose] public section

/-! A structurally recursive maximum on the full integer box. The grid is
visited by coordinate and filtered at the leaves. No list of grid points
or finite sets is constructed by the executable reference. -/
namespace Work2.Arithmetic
namespace SafeGrid
open CountBridge.SafeN

def scan (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | n+1 => max (scan f n) (f (n+1))

theorem scan_le (f : ℕ → ℕ) (n b : ℕ) :
    scan f n ≤ b ↔ ∀ k ≤ n, f k ≤ b := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan, max_le_iff, ih]
    constructor
    · rintro ⟨h,hl⟩ k hk
      by_cases e : k = n+1
      · exact e.symm ▸ hl
      · exact h k (by omega)
    · exact fun h => ⟨fun k hk => h k (by omega), h _ le_rfl⟩

def box (M : ℕ) : (n : ℕ) → ((Fin n → ℤ) → ℕ) → ℕ
  | 0, f => f Fin.elim0
  | n+1, f => scan (fun k =>
      box M n (fun j => f (Fin.cons (α := fun _ => ℤ) ((k:ℤ) - 2*(M:ℤ)) j))) (4*M)

theorem box_le (M n : ℕ) (f : (Fin n → ℤ) → ℕ) (b : ℕ) :
    box M n f ≤ b ↔ ∀ j ∈ gridKeys n M, f j ≤ b := by
  simp only [gridKeys, Fintype.mem_piFinset, Finset.mem_Icc]
  induction n with
  | zero =>
    rw [box]
    constructor
    · intro h j _
      have e : j = Fin.elim0 := funext fun i => Fin.elim0 i
      exact e.symm ▸ h
    · exact fun h => h _ (fun i => Fin.elim0 i)
  | succ n ih =>
    rw [box, scan_le]
    constructor
    · intro h j hj
      let k := (j 0 + 2*(M:ℤ)).toNat
      have ha := hj 0
      have hk : k ≤ 4*M := by unfold k; omega
      have ek : (k:ℤ) - 2*(M:ℤ) = j 0 := by unfold k; omega
      have hh := (ih _).mp (h k hk) (Fin.tail j) (fun i => hj i.succ)
      rw [ek, Fin.cons_self_tail] at hh
      exact hh
    · intro h k hk
      apply (ih _).mpr
      intro j hj
      apply h
      intro i
      refine Fin.cases ?_ (fun u => ?_) i
      · rw [Fin.cons_zero]
        omega
      · rw [Fin.cons_succ]
        exact hj u

def retainedMax (n M S : ℕ) (f : (Fin n → ℤ) → ℕ) : ℕ :=
  box M n (fun j =>
    if sumFin n (fun i => |centerQ M j i|) ≤ 2-1/(S:ℚ)+n/(2*(M:ℚ))
    then f j else 0)

theorem retainedMax_eq (n M S : ℕ) (f : (Fin n → ℤ) → ℕ) :
    retainedMax n M S f = (tensorGridQ n M S).sup f := by
  apply eq_of_forall_ge_iff
  intro b
  rw [retainedMax, box_le, Finset.sup_le_iff]
  simp only [tensorGridQ, Finset.mem_filter, sumFin_eq]
  constructor
  · rintro h j ⟨hj,hb⟩
    simpa only [ite_eq_left hb] using h j hj
  · intro h j hj
    split
    · exact h j ⟨hj,by assumption⟩
    · exact Nat.zero_le _

end SafeGrid

def tensorGridFloorSafe (n : ℕ) (K σ : ℚ) (e : ℕ)
    (N : (Fin n → ℚ) → ℕ → ℕ → ℕ) : ℕ :=
  let D := physicalTaper n K σ e
  let M := physicalMesh n K σ e
  max 2 (SafeGrid.retainedMax n M (tensorS σ) (fun j => N (centerQ M j) D e))

theorem tensorGridFloorSafe_eq : tensorGridFloorSafe = tensorGridFloor := by
  funext n K σ e N
  simp only [tensorGridFloorSafe, tensorGridFloor, SafeGrid.retainedMax_eq]

#print axioms tensorGridFloorSafe
#print axioms tensorGridFloorSafe_eq
end Work2.Arithmetic
