module

public import Work2.W9CellWeights

@[expose] public section

/-! Removing any finite common family from an injective occurrence sum. Each
remaining tuple has a coordinate outside the common family. -/
noncomputable section
open Finset Set Filter Classical
namespace Work2.Arithmetic
open Model

theorem tuple_product_sum {A : Type*} (w : A→ℝ) (hw : Summable w) (hn : 0≤w) (n : ℕ) :
    HasSum (fun q : Fin n→A => ∏ i,w (q i)) ((∑' a,w a)^n) := by
  induction n with
  | zero => simpa using (hasSum_fintype (fun q : Fin 0→A => ∏ i,w (q i)))
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => A)
    apply e.hasSum_iff.mp
    have hs := hw.mul_of_nonneg ih.summable hn (fun _ => Finset.prod_nonneg fun _ _ => hn _)
    have h := (hw.hasSum.mul_eq ih hs.hasSum).symm ▸ hs.hasSum
    simpa [e,Function.comp_def,Fin.prod_univ_succ,pow_succ',Fin.consEquiv] using h

private theorem product_tail {n : ℕ} (x : Coordinates n) {r : ℝ} (hr : 0≤r) (i : Fin n)
    (hi : r≤|x i|) :
    ∏ j,(1+‖x j‖)^(-(6:ℝ)) ≤ (1/(1+r)^2)*∏ j,polyWeight (x j) := by
  classical
  let f := fun j => 1/(1+|x j|)^2
  have hf j : 0 ≤ f j := by dsimp [f];positivity
  have hf' j : f j≤1 := by dsimp [f];rw [div_le_one (by positivity)]; nlinarith [abs_nonneg (x j),sq_nonneg (|x j|)]
  have hsplit (j : Fin n) : (1+‖x j‖)^(-(6:ℝ)) = f j*polyWeight (x j) := by
    rw [Real.rpow_neg (by positivity),show (1+‖x j‖)^(6:ℝ)=(1+‖x j‖)^6 from Real.rpow_natCast _ 6,Real.norm_eq_abs]
    dsimp [f,polyWeight]
    field_simp
  simp_rw [hsplit]
  rw [Finset.prod_mul_distrib]
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun j _ => polyWeight_nonneg _)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  calc _ ≤ f i*1 := mul_le_mul_of_nonneg_left (Finset.prod_le_one₀ (fun j _ => hf j) (fun j _ => hf' j)) (hf i)
       _ ≤ _ := by rw [mul_one];apply div_le_div_of_nonneg_left (by norm_num) (by positivity); gcongr

def tupleSum {A : Type*} {n : ℕ} (x : A→ℝ) (F : SchwartzMap (Coordinates n) ℂ) :=
  ∑' l : Fin n ↪ A,F (fun i => x (l i))

private def tupleMap {A B : Type*} {n : ℕ} (e : B ↪ A) : (Fin n ↪ B) ↪ (Fin n ↪ A) :=
  ⟨fun l => l.trans e,fun l m h => by ext i;exact e.injective (DFunLike.congr_fun h i)⟩

theorem outside_tuple_bound {A B : Type*} [Fintype B] {n : ℕ} (x : A→ℝ) (e : B↪A)
    (F : SchwartzMap (Coordinates n) ℂ) {r K : ℝ} (hr : 0≤r) (hK : 0≤K)
    (hF : ∀ z, ‖F z‖ ≤ K*∏ j,(1+‖z j‖)^(-(6:ℝ)))
    (hout : ∀ a, a∉Set.range e → r≤|x a|)
    (hs : Summable (fun a => polyWeight (x a))) :
    ‖tupleSum x F - ∑ l : Fin n ↪ B,F (fun i => x (e (l i)))‖ ≤
      K/(1+r)^2*(∑' a,polyWeight (x a))^n := by
  classical
  let w := fun a => polyWeight (x a)
  let prod := fun q : Fin n→A => ∏ i,w (q i)
  have hw := tuple_product_sum w hs (fun a => polyWeight_nonneg _) n
  have hpos (q) : 0≤prod q := Finset.prod_nonneg fun i _ => polyWeight_nonneg _
  let map := tupleMap (n:=n) e
  let T := Finset.univ.map map
  let G (l : Fin n↪A) := F (fun i => x (l i))
  let G0 := fun l : {l : Fin n↪A // l∉T} => G l.val
  let E : {l : Fin n↪A // l∉T} → (Fin n→A) := fun l => l.val
  have hE : Function.Injective E := DFunLike.coe_injective.comp Subtype.val_injective
  have hrest (l : {l : Fin n↪A // l∉T}) : ‖G0 l‖ ≤ K/(1+r)^2*prod (E l) := by
    have hbad : ∃ i, l.val i ∉ Set.range e := by
      by_contra! h
      choose v hv using h
      let v' : Fin n ↪ B := ⟨v,fun i j h => l.val.injective (by rw [← hv i,← hv j,h])⟩
      apply l.property
      exact Finset.mem_map.mpr ⟨v',Finset.mem_univ _,DFunLike.ext _ _ (fun i => hv i)⟩
    obtain ⟨i,hi⟩ := hbad
    apply (hF _).trans
    have hlim := product_tail (fun j => x (l.val j)) hr i (hout _ hi)
    calc
      _ ≤ K*((1/(1+r)^2)*∏ j,polyWeight (x (l.val j))) := mul_le_mul_of_nonneg_left hlim hK
      _ = _ := by dsimp [prod,E,w];ring
  have hfac : 0≤K/(1+r)^2 := by positivity
  have hdom := (hw.summable.mul_left (K/(1+r)^2)).comp_injective hE
  have hsum : Summable (fun l => ‖G0 l‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hrest hdom
  have hfull : Summable G := (T.summable_compl_iff).mp hsum.of_norm
  have he := hfull.sum_add_tsum_subtype_compl T
  have hT : ∑ l∈T,G l = ∑ l : Fin n↪B,F (fun i => x (e (l i))) := by rw [show T=Finset.univ.map map from rfl, Finset.sum_map]; rfl
  rw [hT] at he
  change ‖(∑' l,G l)-_‖≤_
  rw [←he,add_sub_cancel_left]
  apply (norm_tsum_le_tsum_norm hsum).trans
  apply (hsum.tsum_le_tsum hrest hdom).trans
  have hinj := Summable.tsum_le_tsum_of_inj E hE (fun q _ => mul_nonneg hfac (hpos q))
    (fun l => le_rfl) hdom (hw.summable.mul_left (K/(1+r)^2))
  simpa [tsum_mul_left,hw.tsum_eq,prod,w] using hinj

#print axioms outside_tuple_bound
end Work2.Arithmetic
