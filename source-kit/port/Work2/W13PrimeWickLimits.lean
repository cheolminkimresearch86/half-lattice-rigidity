module

public import Work2.W13PrimeWick
public import Work2.W13PrimeRowTotal

@[expose] public section

/-! Analytic estimates on the actual finite prime-name space of a partition.
Names 0 and 1 are present in the finite index type and have zero rows. -/
noncomputable section
open Finset Classical Filter
open scoped Topology
namespace Work2.Arithmetic

private theorem ignore_names_zero_one (w : ℕ→ℝ) (hw : ∀k,0≤w k) (h₀ : w 0=0) (h₁ : w 1=0) (n : ℕ) :
    (∑ i : Fin n,w i.val) ≤ ∑ k ∈ range n,w (k+2) := by
  rw [Fin.sum_univ_eq_sum_range]
  calc
    _ ≤ ∑ k ∈ range (2+n),w k := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun k _ _ => hw k)
    _ = _ := by rw [sum_range_add];simp [sum_range_succ,h₀,h₁,Nat.add_comm 2]

def largeConstant {r : ℕ} (C : Fin r→ℝ) := (∏ i,C i)*(primeGroupConstant r*(2*(2*(r:ℝ))^r))
def pairConstant (b C : Fin 2→ℝ) := 2*(C 0*C 1)*((b 0)^2/2+10*b 0+128)

theorem large_named_mass {r : ℕ} (hr : 3≤r) {T : ℝ} (hT : 1<T) (b : Fin r→ℝ)
    (G : Fin r→ℝ→ℂ) (C : Fin r→ℝ) (hG : ∀i x,‖G i x‖≤C i) (N : ℕ) :
    (∑ p : Fin N,‖localPrimeRow T b G p.val‖) ≤ largeConstant C/(Real.log T)^r := by
  have H := ignore_names_zero_one (fun p => ‖localPrimeRow T b G p‖) (fun _ => norm_nonneg _)
    (by simp [inactive_small_name (show 0<r by omega) T b G (p:=0) (by decide)])
    (by simp [inactive_small_name (show 0<r by omega) T b G (p:=1) (by decide)]) N
  exact (H.trans (actual_large_prime_mass hr hT b G C hG N)).trans_eq (by unfold largeConstant;ring)

theorem pair_named_mass {T : ℝ} (hT : 1<T) (hl : 1≤Real.log T) (b C : Fin 2→ℝ)
    (hb : 0≤b 0) (G : Fin 2→ℝ→ℂ) (hG : ∀i x,‖G i x‖≤C i) (N : ℕ) :
    (∑ p : Fin N,‖localPrimeRow T b G p.val‖) ≤ pairConstant b C := by
  have H := ignore_names_zero_one (fun p => ‖localPrimeRow T b G p‖) (fun _ => norm_nonneg _)
    (by simp [inactive_small_name (by decide : 0<2) T b G (p:=0) (by decide)])
    (by simp [inactive_small_name (by decide : 0<2) T b G (p:=1) (by decide)]) N
  exact H.trans (actual_single_pair_mass hT hl b hb G C hG N)

theorem pair_named_collision {T : ℝ} (hT : 1<T) (b d : Fin 2→ℝ) (G H : Fin 2→ℝ→ℂ)
    (C D : Fin 2→ℝ) (hG : ∀i x,‖G i x‖≤C i) (hH : ∀i x,‖H i x‖≤D i) (N : ℕ) :
    (∑ p : Fin N,‖localPrimeRow T b G p.val‖*‖localPrimeRow T d H p.val‖) ≤
      ((4*C 0*C 1)*(4*D 0*D 1)*(2*(2*4:ℝ)^4))/(Real.log T)^4 := by
  let w (p : ℕ) := ‖localPrimeRow T b G p‖*‖localPrimeRow T d H p‖
  have U := ignore_names_zero_one w (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (by simp [w,inactive_small_name (by decide : 0<2) T b G (p:=0) (by decide)])
    (by simp [w,inactive_small_name (by decide : 0<2) T b G (p:=1) (by decide)]) N
  exact (U.trans (actual_pair_collision_mass hT b d G H C D hG hH N)).trans_eq (by ring)

private theorem log_power_decay {r : ℕ} (hr : 0<r) (K : ℝ) :
    Tendsto (fun T : ℝ => K/(Real.log T)^r) atTop (𝓝 0) := by
  exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hr.ne').comp Real.tendsto_log_atTop)

theorem large_named_mass_limit {r : ℕ} (hr : 3≤r) (b : Fin r→ℝ) (G : Fin r→ℝ→ℂ)
    (C : Fin r→ℝ) (hG : ∀i x,‖G i x‖≤C i) (N : ℝ→ℕ) :
    Tendsto (fun T : ℝ => ∑ p : Fin (N T),‖localPrimeRow T b G p.val‖) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => sum_nonneg fun _ _ => norm_nonneg _)
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT using large_named_mass hr hT b G C hG (N T)
  · exact log_power_decay (by omega : 0<r) _

theorem pair_named_collision_limit (b d : Fin 2→ℝ) (G H : Fin 2→ℝ→ℂ)
    (C D : Fin 2→ℝ) (hG : ∀i x,‖G i x‖≤C i) (hH : ∀i x,‖H i x‖≤D i) (N : ℝ→ℕ) :
    Tendsto (fun T : ℝ => ∑ p : Fin (N T),‖localPrimeRow T b G p.val‖*‖localPrimeRow T d H p.val‖)
      atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT using pair_named_collision hT b d G H C D hG hH (N T)
  · exact log_power_decay (by decide : 0<4) _

#print axioms large_named_mass_limit
#print axioms pair_named_collision_limit
end Work2.Arithmetic
