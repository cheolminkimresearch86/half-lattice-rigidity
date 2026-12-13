module

public import Work2.Sharpness

@[expose] public section

/-! The sampler in the coordinates of the four block rules of Proposition 1. -/
namespace Work2.Sharpness

theorem C_active_pair (p : Fin 4) (k : ℤ) (u : Coins) :
    (readSite (.inl 0) p (4*k+p.val) u, readSite (.inl 0) p (4*k+p.val+2) u) =
      if u k=0 then (2,0) else (0,2) := by
  have h₀ : (4*k+(p.val:ℤ))-(p.val:ℤ) = 4*k := by ring
  have h₂ : (4*k+(p.val:ℤ)+2)-(p.val:ℤ) = 4*k+2 := by ring
  have hdiv : (4*k+2)/4 = k := by omega
  generalize hb : u k = b
  fin_cases b <;>
    norm_num [readSite,h₀,h₂,hdiv,hb, show (4*k+2)%4=2 by omega, show (4*k+2)%2=0 by omega] <;> omega

theorem C_inactive_parity (p : Fin 4) (j : ℤ) (h : (j-(p.val:ℤ))%2=1) (u : Coins) :
    readSite (.inl 0) p j u = 0 := by simp [readSite,h]

theorem B_block (p : Fin 4) (k : ℤ) (r : Fin 4) (u : Coins) :
    readSite (.inl 1) p (4*k+p.val+r.val) u =
      if (u k).val = r.val%2 then 1 else 0 := by
  have h₀ : (4*k+(p.val:ℤ)+(r.val:ℤ))-(p.val:ℤ) = 4*k+(r.val:ℤ) := by ring
  have hdiv : (4*k+(r.val:ℤ))/4=k := by have := r.isLt; omega
  have hmod : ((4*k+(r.val:ℤ))%2).toNat = r.val%2 := by omega
  simp [readSite,h₀,hdiv,hmod]

theorem P_parity (p : Fin 4) (j : ℤ) (u : Coins) :
    readSite (.inl 2) p j u = if (j-(p.val:ℤ))%2 = 0 then 1 else 0 := by
  simp [readSite,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide]

/-- Every integer is a unique endpoint of a unique dimer for any odd distance. -/
theorem J_partition (n : ℕ) (p : Fin 4) (j : ℤ) :
    ∃! t : ℤ × Fin 2, j = 2*t.1+(p.val:ℤ)+(t.2.val:ℤ)*(2*(n:ℤ)+1) := by
  by_cases h : (j-(p.val:ℤ))%2=0
  · refine ⟨⟨(j-p.val)/2,0⟩, ?_, ?_⟩
    · dsimp; omega
    · rintro ⟨k,b⟩ hb
      fin_cases b <;> norm_num at hb ⊢ <;> omega
  · refine ⟨⟨(j-p.val-(2*(n:ℤ)+1))/2,1⟩, ?_, ?_⟩
    · dsimp; omega
    · rintro ⟨k,b⟩ hb
      fin_cases b <;> norm_num at hb ⊢ <;> omega

theorem J_pair (n : ℕ) (p : Fin 4) (k : ℤ) (u : Coins) :
    (readSite (.inr n) p (2*k+p.val) u, readSite (.inr n) p (2*k+p.val+(2*(n:ℤ)+1)) u) =
      if u k=0 then (1,0) else (0,1) := by
  have hx : 2*k+(p.val:ℤ)-(p.val:ℤ)=2*k := by ring
  have hy : 2*k+(p.val:ℤ)+(2*(n:ℤ)+1)-(p.val:ℤ)=2*k+(2*(n:ℤ)+1) := by ring
  have hz : (2*k+(2*(n:ℤ)+1))%2≠0 := by omega
  have hr : (2*k+(2*(n:ℤ)+1)-(2*(n:ℤ)+1))/2=k := by omega
  generalize hb : u k = b
  fin_cases b <;> norm_num [readSite,hx,hy,hz,hr,hb]

#print axioms C_active_pair
#print axioms C_inactive_parity
#print axioms B_block
#print axioms P_parity
#print axioms J_partition
#print axioms J_pair
end Work2.Sharpness
