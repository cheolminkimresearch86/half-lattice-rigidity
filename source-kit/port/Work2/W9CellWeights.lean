module

public import Work2.W9SignedWindows
public import Work2.WeightedCells

@[expose] public section

/-! A logarithmic cell-count bound implies absolute summability of translated
one-dimensional polynomial weights. The estimate applies to arbitrary labelled
families and will be tensorized before restricting to injective tuples. -/
noncomputable section
open Finset Set
namespace Work2.Arithmetic

def polyWeight (x : ℝ) := 1/(1+|x|)^4

theorem polyWeight_nonneg (x : ℝ) : 0≤polyWeight x := by unfold polyWeight;positivity

def CellBudget {ι : Type*} (pos : ι→ℝ) (C : ℝ) : Prop :=
  ∀ (j : ℤ) (s : Finset ι), (∀ i∈s, pos i∈Icc (j:ℝ) (j+1)) →
    (s.card:ℝ)≤C*(1+|(j:ℝ)|)

theorem polyWeight_budget {ι : Type*} (pos : ι→ℝ) {C : ℝ} (hC : 0≤C) (hc : CellBudget pos C) :
    Summable (fun i => polyWeight (pos i)) ∧
    (∑' i,polyWeight (pos i)) ≤ C*(∑' j : ℤ,tailWeight j) := by
  classical
  let cell (i : ι) := ⌊pos i⌋
  have cell_mem (i : ι) : pos i∈Icc (cell i:ℝ) (cell i+1) :=
    ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  have hcell {j : ℤ} {x : ℝ} (hx : x∈Icc (j:ℝ) (j+1)) : polyWeight x ≤ 16/(1+|(j:ℝ)|)^4 := by
    have hj : |(j:ℝ)|≤|x|+1 := by
      apply abs_le.mpr;constructor <;> linarith [hx.1,hx.2,le_abs_self x,neg_le_abs x]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h' := pow_le_pow_left₀ (by positivity : 0≤1+|(j:ℝ)|)
      (show 1+|(j:ℝ)|≤2*(1+|x|) by linarith [abs_nonneg x]) 4
    nlinarith
  have hb (s : Finset ι) : ∑ i ∈ s,polyWeight (pos i) ≤ C*(∑' j : ℤ,tailWeight j) := by
    let J := s.image cell
    have hmaps : Set.MapsTo cell (s:Set ι) (J:Set ℤ) := fun _ h => Finset.mem_image_of_mem _ h
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun i => polyWeight (pos i))]
    calc
      _ ≤ ∑ j ∈ J,C*tailWeight j := by
        apply Finset.sum_le_sum
        intro j hj
        let T := s.filter (fun i => cell i=j)
        have hmem (i : ι) (hi : i∈T) : pos i∈Icc (j:ℝ) (j+1) := (Finset.mem_filter.mp hi).2 ▸ cell_mem i
        calc _ ≤ ∑ _i ∈ T,16/(1+|(j:ℝ)|)^4 := Finset.sum_le_sum (fun i h => hcell (hmem i h))
             _ = (T.card:ℝ)*(16/(1+|(j:ℝ)|)^4) := by simp
             _ ≤ (C*(1+|(j:ℝ)|))*(16/(1+|(j:ℝ)|)^4) := mul_le_mul_of_nonneg_right (hc j T hmem) (by positivity)
             _ ≤ _ := by
               have hn : 0<1+|(j:ℝ)| := by positivity
               unfold tailWeight
               have hh : 16/(1+|(j:ℝ)|)^3 ≤ 16/(1+|(j:ℝ)|)^2 := by
                 apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
                 nlinarith [mul_nonneg (sq_nonneg (1+|(j:ℝ)|)) (abs_nonneg (j:ℝ))]
               calc _ = C*(16/(1+|(j:ℝ)|)^3) := by field_simp
                    _ ≤ _ := mul_le_mul_of_nonneg_left hh hC
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ hC
        exact tailWeight_summable.sum_le_tsum J (fun i _ => by unfold tailWeight;positivity)
  have hs := summable_of_sum_le (fun i => polyWeight_nonneg (pos i)) hb
  exact ⟨hs,hs.tsum_le_of_sum_le hb⟩

theorem signed_cell_budget (Y : W10.Ordinates) {C V u : ℝ} (hC : 0≤C) (hV : 0≤V)
    (hu : |u|≤V)
    (hg : ∀ x : ℝ, ((Y.signedClosed x (x+1)).card:ℝ) ≤ C*(1+Real.log (2+|x|))) :
    CellBudget (fun p => Y.signed p-u) (2*C*(1+Real.log (2+V))) := by
  intro j s hs
  have hsubset : s⊆Y.signedClosed (u+j) (u+j+1) := by
    intro i hi
    obtain ⟨hl,hr⟩ := hs i hi
    dsimp only at hl hr
    exact (Y.mem_signedClosed _ _ _).mpr ⟨by linarith,by linarith⟩
  apply (Nat.cast_le.mpr (Finset.card_le_card hsubset)).trans ((hg _).trans ?_)
  have hlog := Real.log_le_log (by positivity : 0<2+|u+j|) (show 2+|u+j|≤(2+V)*(1+|(j:ℝ)|) by
    nlinarith [abs_add_le u (j:ℝ),abs_nonneg (j:ℝ),mul_nonneg hV (abs_nonneg (j:ℝ))])
  rw [Real.log_mul (by positivity) (by positivity)] at hlog
  have hL := Real.log_nonneg (by linarith : 1≤2+V)
  have hlg := Real.log_le_sub_one_of_pos (by positivity : 0<1+|(j:ℝ)|)
  calc _ ≤ C*(2*(1+Real.log (2+V))*(1+|(j:ℝ)|)) := by
         apply mul_le_mul_of_nonneg_left _ hC
         nlinarith [mul_nonneg (abs_nonneg (j:ℝ)) hL,abs_nonneg (j:ℝ)]
       _ = _ := by ring

#print axioms polyWeight_budget
end Work2.Arithmetic
