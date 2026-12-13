module

public import Work2.W10Limits
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

/-! The moving-unit-cell argument from the translated third-moment estimate to
the squared local partner-count budget. -/
noncomputable section
open Filter Finset Set MeasureTheory
open scoped Topology
namespace Work2.W10.Ordinates

def unitSites (Y : Ordinates) (u : ℝ) := (Y.prefixSites (u+1)).filter (fun j => u≤Y.y j)

@[simp] theorem mem_unitSites (Y : Ordinates) {u : ℝ} {j : ℕ} :
    j ∈ Y.unitSites u ↔ u ≤ Y.y j ∧ Y.y j ≤ u+1 := by simp [unitSites,and_comm]

private def weight (Y : Ordinates) (M : ℝ) (i : ℕ) (u : ℝ) : ℝ :=
  (Set.Ioc (Y.y i-1) (Y.y i)).indicator (fun _ => ((Y.neighbors M i).card:ℝ)^2) u

private theorem weight_int (Y : Ordinates) (M : ℝ) (i : ℕ) :
    Integrable (Y.weight M i) := by
  apply (integrable_indicator_iff measurableSet_Ioc).2
  exact integrableOn_const measure_Ioc_lt_top.ne

private theorem int_weight (Y : Ordinates) (M V : ℝ) {i : ℕ} (hi : i ∈ Y.prefixSites V) :
    ∫ u in Set.Ioc (-1) V, Y.weight M i u = ((Y.neighbors M i).card:ℝ)^2 := by
  unfold weight
  rw [setIntegral_indicator measurableSet_Ioc,Set.inter_eq_right.mpr
    (Set.Ioc_subset_Ioc (by linarith [Y.positive i]) ((Y.mem_prefix _ _).mp hi)),
    setIntegral_const,Real.volume_real_Ioc_of_le (by linarith : Y.y i-1 ≤ Y.y i)]
  simp

private theorem covered (Y : Ordinates) {J : ℕ} {u x : ℝ} (hx : |x-u| ≤ J) :
    ∃ k ∈ Finset.range (2*J+1), u+((k:ℝ)-J)≤x ∧ x≤u+((k:ℝ)-J)+1 := by
  let k := ⌊x-u+J⌋₊
  have hh := abs_le.mp hx
  have hn : 0≤x-u+J := by linarith
  refine ⟨k,Finset.mem_range.mpr ((Nat.floor_lt hn).mpr ?_),?_,?_⟩
  · push_cast;linarith
  · linarith [Nat.floor_le hn]
  · linarith [Nat.lt_floor_add_one (x-u+J)]

private theorem pointwise (Y : Ordinates) {M V : ℝ} {J : ℕ} (hMJ : M+1≤J)
    (hM : 0≤M) (u : ℝ) (Q : ℝ→ℝ) (hQ : ∀ t,(Y.unitSites t).card≤Q t) :
    ∑ i ∈ Y.prefixSites V, Y.weight M i u ≤
    ((2*J+1:ℕ):ℝ)^2 * ∑ k ∈ Finset.range (2*J+1), Q (u+((k:ℝ)-J))^3 := by
  classical
  let S := Finset.range (2*J+1)
  let W := S.biUnion fun k => Y.unitSites (u+((k:ℝ)-J))
  let A := (Y.prefixSites V).filter (fun i => u ∈ Set.Ioc (Y.y i-1) (Y.y i))
  have hw {j : ℕ} (hj : |Y.y j-u| ≤ J) : j ∈ W := by
    obtain ⟨k,hk,hk'⟩ := covered Y hj
    exact Finset.mem_biUnion.mpr ⟨k,hk,(Y.mem_unitSites).mpr hk'⟩
  have hWi (i : ℕ) (hi : i ∈ A) : |Y.y i-u| ≤ 1 := by
    obtain ⟨_,h1,h2⟩ := Finset.mem_filter.mp hi
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hA : A⊆W := fun i hi => hw ((hWi i hi).trans (by linarith))
  have hCi (i : ℕ) (hi : i ∈ A) : Y.neighbors M i ⊆ W := by
    intro j hj
    have := ((Y.mem_neighbors _ _ _).mp hj).2
    apply hw
    calc |Y.y j-u| ≤ |Y.y j-Y.y i| + |Y.y i-u| := abs_sub_le _ _ _
         _ ≤ _ := by linarith [hWi i hi]
  have hW : (W.card:ℝ) ≤ ∑ k ∈ S,Q (u+((k:ℝ)-J)) := by
    have hnat : W.card ≤ ∑ k ∈ S,(Y.unitSites (u+((k:ℝ)-J))).card := Finset.card_biUnion_le
    have hreal := Nat.cast_le (α:=ℝ).mpr hnat
    push_cast at hreal
    apply hreal.trans
    exact Finset.sum_le_sum (fun k _ => hQ _)
  have hconv := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg S (f:=fun k : ℕ => Q (u+((k:ℝ)-J)))
    (p:=(3:ℝ)) (by norm_num) (fun k _ => (Nat.cast_nonneg _).trans (hQ _))
  have hc : (∑ k ∈ S,Q (u+((k:ℝ)-J)))^3 ≤ ((2*J+1:ℕ):ℝ)^2 * ∑ k ∈ S,Q (u+((k:ℝ)-J))^3 := by
    norm_num [S,Real.rpow_natCast] at hconv ⊢
    convert hconv using 2
  calc
    _ = ∑ i ∈ A,((Y.neighbors M i).card:ℝ)^2 := by
      simp [weight,Set.indicator,Finset.sum_filter,A]
    _ ≤ ∑ _i ∈ A,(W.card:ℝ)^2 := Finset.sum_le_sum fun i hi => by
      gcongr
      exact hCi i hi
    _ = (A.card:ℝ)*(W.card:ℝ)^2 := by simp
    _ ≤ (W.card:ℝ)^3 := by
      have ha : (A.card:ℝ) ≤ W.card := by exact_mod_cast Finset.card_le_card hA
      nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg (W.card:ℝ))]
    _ ≤ _ := (pow_le_pow_left₀ (Nat.cast_nonneg _) hW 3).trans hc

theorem pairMoment_from_unit_cubes (Y : Ordinates) (Q : ℝ→ℝ) (hQ : ∀ t,(Y.unitSites t).card≤Q t)
    (hIQ : ∀ a b, IntervalIntegrable (fun u => Q u^3) volume a b)
    (hMom : ∃ C : ℝ, ∀ Z : ℝ, 1≤Z → (∫ u in (-Z)..Z, Q u^3) ≤ C*(Z+1))
    (M : ℝ) (hM : 0≤M) :
    ∃ C : ℝ, ∀ V : ℝ, 1≤V → (Y.pairMoment M V:ℝ)/V ≤ C := by
  classical
  obtain ⟨C,hC⟩ := hMom
  obtain ⟨J,hJ⟩ := exists_nat_gt (M+1)
  let D := 2*J+1
  refine ⟨(D:ℝ)^3*|C| *((J:ℝ)+3),?_⟩
  intro V hV
  have hV' : 0<V := by linarith
  let Z := V+J+1
  have hZ : 1≤Z := by dsimp [Z]; linarith [Nat.cast_nonneg (α:=ℝ) J]
  let shift (k : ℕ) : ℝ := (k:ℝ)-J
  let H (k : ℕ) (u : ℝ) := Q (u+shift k)^3
  have hI (k : ℕ) : IntervalIntegrable (H k) volume (-1) V := by
    simpa [H] using (hIQ (-1+shift k) (V+shift k)).comp_add_right (shift k)
  have hsingle (k : ℕ) (hk : k∈Finset.range D) : (∫ u in (-1)..V,H k u) ≤ |C| *(Z+1) := by
    have hk' : (k:ℝ) ≤ 2*J := by
      have : k ≤ 2*J := by have := Finset.mem_range.mp hk; dsimp [D] at *;omega
      exact_mod_cast this
    rw [show (∫ u in (-1)..V,H k u) = ∫ u in (-1+shift k)..(V+shift k),Q u^3 from
      intervalIntegral.integral_comp_add_right (fun t => Q t^3) (shift k)]
    apply (intervalIntegral.integral_mono_interval (c:=-Z) (d:=Z) ?_ (by linarith) ?_
        (Filter.Eventually.of_forall (fun u => pow_nonneg ((Nat.cast_nonneg _).trans (hQ u)) 3)) (hIQ _ _)).trans
    · exact (hC Z hZ).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
    · dsimp [shift,Z];linarith [Nat.cast_nonneg (α:=ℝ) k]
    · dsimp [shift,Z];linarith
  have hL (i : ℕ) : IntervalIntegrable (Y.weight M i) volume (-1) V := (Y.weight_int M i).intervalIntegrable
  have h := intervalIntegral.integral_mono_on (show (-1:ℝ)≤V by linarith)
    (IntervalIntegrable.sum (Y.prefixSites V) (fun i _ => hL i))
    ((IntervalIntegrable.sum (Finset.range D) (fun k _ => hI k)).const_mul ((D:ℝ)^2))
    (fun u _ => by simpa [Finset.sum_apply,H,D,shift] using Y.pointwise (V:=V) hJ.le hM u Q hQ)
  simp only [Finset.sum_apply] at h
  rw [intervalIntegral.integral_finsetSum (fun i _ => hL i),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun k _ => hI k)] at h
  have hint (i : ℕ) (hi : i ∈ Y.prefixSites V) :
      (∫ u in (-1)..V,Y.weight M i u)=((Y.neighbors M i).card:ℝ)^2 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact Y.int_weight M V hi
  rw [Finset.sum_congr rfl hint] at h
  have hsum := Finset.sum_le_sum hsingle
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hsum
  apply (div_le_iff₀ hV').mpr
  unfold pairMoment
  push_cast
  apply h.trans ((mul_le_mul_of_nonneg_left hsum (sq_nonneg _)).trans ?_)
  have hh : Z+1 ≤ ((J:ℝ)+3)*V := by
    dsimp [Z]
    nlinarith [mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg J)]
  calc _ = (D:ℝ)^3*|C| *(Z+1) := by ring
       _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hh (show 0≤(D:ℝ)^3*|C| by positivity)]

#print axioms pairMoment_from_unit_cubes
end Work2.W10.Ordinates
