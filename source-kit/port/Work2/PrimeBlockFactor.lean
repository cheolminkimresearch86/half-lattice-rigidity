module

public import Work2.PrimePartition

@[expose] public section

/-! The diagonal is exactly a sum of products of local same-prime block rows. -/
noncomputable section
open Finset Classical
set_option maxHeartbeats 900000
namespace Work2.Arithmetic

local instance qFintype {A : Type*} [Finite A] (s : Setoid A) : Fintype (Quotient s) := Fintype.ofFinite _

abbrev LabelBlock {A : Type*} (s : Setoid A) (c : Quotient s) := {i : A // Quotient.mk s i=c}

theorem product_over_fibers {A B M : Type*} [Fintype A] [Fintype B] [DecidableEq B] [CommMonoid M]
    (f : A→B) (g : A→M) : (∏ b, ∏ i : {i // f i=b},g i.1) = ∏ i,g i := by
  rw [←Fintype.prod_sigma']
  exact (Equiv.sigmaFiberEquiv f).prod_comp g

private theorem modePrime_data {r : ℕ} {T : ℝ} {b : Fin r→ℝ} {G : Fin r→ℝ→ℂ}
    (q : ∀ i,PrimeMode T (b i)) (h : (∏ i,modeCoefficient T (b i) (G i) (q i)) ≠ 0) :
    ∃ e : Fin r→ℕ, (∀ i,(modePrime (q i)).Prime) ∧ (∀ i,0<e i) ∧
      (∀ i,(modePrime (q i))^e i=modeInteger (q i)) := by
  obtain ⟨p,e,hp,he,hpe⟩ := mode_prime_power_data q h
  have heq (i) : modePrime (q i)=p i := by rw [modePrime,←hpe,Nat.pow_minFac (he i).ne',(hp i).minFac_eq]
  exact ⟨e,fun i => heq i ▸ hp i,he,fun i => heq i ▸ hpe i⟩

def blockProduct {A : Type*} [Fintype A] {T : ℝ} {b : A→ℝ} (q : ∀ i,PrimeMode T (b i)) (d : Bool) :=
  ∏ i, if (q i).1=d then modeInteger (q i) else 1

private theorem block_balance {r : ℕ} {T : ℝ} {b : Fin r→ℝ} {G : Fin r→ℝ→ℂ}
    (x : PatternChoice (Fin r) (Fin (maxMode T b+1))) (q : ∀ i,PrimeMode T (b i))
    (h : (∏ i,modeCoefficient T (b i) (G i) (q i)) ≠ 0)
    (hx : (fun i => primeName i (q i))=patternFunction x) (hdiag : modeProduct q true=modeProduct q false)
    (c : Quotient x.1) :
    blockProduct (fun i : LabelBlock x.1 c => q i.1) true = blockProduct (fun i : LabelBlock x.1 c => q i.1) false := by
  obtain ⟨e,hp,he,hpe⟩ := modePrime_data q h
  let p (i : Fin r) := modePrime (q i)
  let f (i : Fin r) := Quotient.mk x.1 i
  let z := (x.2 c).val
  have H (i) : p i=z ↔ f i=c := by
    have hn : (primeName i (q i)).val=p i := rfl
    rw [←hn,congrFun hx i]
    exact Fin.ext_iff.symm.trans x.2.injective.eq_iff
  have hprod (d : Bool) : (∏ i ∈ univ.filter (fun i => (q i).1=d),p i^e i)=modeProduct q d := by
    simp [prod_filter,hpe,p,modeProduct]
  have hs := signed_exponent_balance (univ.filter fun i => (q i).1=true) (univ.filter fun i => (q i).1=false)
    p e hp ((hprod true).trans (hdiag.trans (hprod false).symm)) z
  have hv (d : Bool) : (∑ i ∈ univ.filter (fun i => (q i).1=d),if p i=z then e i else 0) =
      ∑ i : LabelBlock x.1 c,if (q i.1).1=d then e i.1 else 0 := by
    rw [←Finset.sum_subtype (s:=univ.filter (fun i => f i=c)) (by simp [f]) (fun i => if (q i).1=d then e i else 0),
      sum_filter,sum_filter]
    apply sum_congr rfl;intro i _;by_cases h₁ : (q i).1=d <;> by_cases h₂ : f i=c <;> simp [h₁,h₂,H]
  have hb (d : Bool) : blockProduct (fun i : LabelBlock x.1 c => q i.1) d =
      z^(∑ i : LabelBlock x.1 c,if (q i.1).1=d then e i.1 else 0) := by
    rw [blockProduct,←Finset.prod_pow_eq_pow_sum]
    apply prod_congr rfl;intro i _
    by_cases hd : (q i.1).1=d
    · simp only [if_pos hd]
      exact (hpe i.1).symm.trans (congrArg (fun a => a^e i.1) ((H _).mpr i.2))
    · simp [hd]
  rw [hv true,hv false] at hs
  rw [hb,hb,hs]

def localValid {A : Type*} [Fintype A] (T : ℝ) (b : A→ℝ) (z : ℕ) (q : ∀ i,PrimeMode T (b i)) : Prop :=
  (∀ i, modePrime (T:=T) (b:=b i) (q i) = z) ∧
    blockProduct (A:=A) (T:=T) (b:=b) q true = blockProduct (A:=A) (T:=T) (b:=b) q false

def localPrimeRow {A : Type*} [Fintype A] [DecidableEq A] (T : ℝ) (b : A→ℝ) (G : A→ℝ→ℂ) (z : ℕ) : ℂ :=
  ∑ q : ∀ i,PrimeMode T (b i), if localValid T b z q then ∏ i, modeCoefficient T (b i) (G i) (q i) else 0

def blockRow {r : ℕ} (T : ℝ) (b : Fin r→ℝ) (G : Fin r→ℝ→ℂ) (s : Setoid (Fin r)) (c : Quotient s)
    (z : Fin (maxMode T b+1)) : ℂ :=
  localPrimeRow T (fun i : LabelBlock s c => b i.1) (fun i => G i.1) z.val

private theorem all_local_valid {r : ℕ} {T : ℝ} {b : Fin r→ℝ} {G : Fin r→ℝ→ℂ}
    (x : PatternChoice (Fin r) (Fin (maxMode T b+1))) (q : ∀ i,PrimeMode T (b i))
    (hz : (∏ i,modeCoefficient T (b i) (G i) (q i))≠0) :
    ((fun i => primeName i (q i))=patternFunction x ∧ modeProduct q true=modeProduct q false) ↔
      ∀ c : Quotient x.1,localValid T (fun i : LabelBlock x.1 c => b i.1) (x.2 c).val (fun i => q i.1) := by
  let f (i : Fin r) := Quotient.mk x.1 i
  constructor
  · rintro ⟨hx,hd⟩ c
    refine ⟨?_,block_balance x q hz hx hd c⟩
    intro i
    exact congrArg Fin.val ((congrFun hx i.1).trans (congrArg x.2 i.2))
  · intro H
    constructor
    · exact funext (fun i => Fin.ext ((H (f i)).1 ⟨i,rfl⟩))
    · have hB (d : Bool) : modeProduct q d = ∏ c : Quotient x.1,blockProduct (A:=LabelBlock x.1 c)
          (T:=T) (b:=fun i => b i.1) (fun i => q i.1) d :=
        (product_over_fibers f (fun i => if (q i).1=d then modeInteger (q i) else 1)).symm
      exact (hB true).trans ((prod_congr rfl (fun c _ => (H c).2)).trans (hB false).symm)

private def blockWeight {r : ℕ} (T : ℝ) (b : Fin r→ℝ) (G : Fin r→ℝ→ℂ)
    (x : PatternChoice (Fin r) (Fin (maxMode T b+1))) (c : Quotient x.1)
    (v : (i : LabelBlock x.1 c)→PrimeMode T (b i.1)) : ℂ :=
  if localValid T (fun i : LabelBlock x.1 c => b i.1) (x.2 c).val v then
    ∏ i : LabelBlock x.1 c,modeCoefficient T (b i.1) (G i.1) (v i) else 0

private theorem block_indicator {r : ℕ} (T : ℝ) (b : Fin r→ℝ) (G : Fin r→ℝ→ℂ)
    (x : PatternChoice (Fin r) (Fin (maxMode T b+1))) (q : ∀ i,PrimeMode T (b i)) :
    (if (fun i => primeName i (q i))=patternFunction x ∧ modeProduct q true=modeProduct q false
      then ∏ i,modeCoefficient T (b i) (G i) (q i) else 0) =
      ∏ c : Quotient x.1, blockWeight T b G x c (fun i => q i.1) := by
  let f (i : Fin r) := Quotient.mk x.1 i
  have pe := product_over_fibers f (fun i => modeCoefficient T (b i) (G i) (q i))
  simp only [blockWeight,Fintype.prod_ite_zero]
  rw [pe]
  by_cases hz : (∏ i,modeCoefficient T (b i) (G i) (q i))=0
  · simp only [hz,ite_self]
  exact if_congr (all_local_valid x q hz) rfl rfl

theorem primeDiagonal_block_factor {r : ℕ} (T : ℝ) (b : Fin r→ℝ) (G : Fin r→ℝ→ℂ) :
    primeDiagonal T b G = ∑ x : PatternChoice (Fin r) (Fin (maxMode T b+1)),
      ∏ c : Quotient x.1,blockRow T b G x.1 c (x.2 c) := by
  refine (primeDiagonal_partition T b G).trans (Finset.sum_congr rfl ?_)
  intro x _
  let f (i : Fin r) := Quotient.mk x.1 i
  refine (Finset.sum_congr rfl fun q _ => block_indicator T b G x q).trans ?_
  exact block_sum_product f (fun i => PrimeMode T (b i)) (blockWeight T b G x)

#print axioms primeDiagonal_block_factor
end Work2.Arithmetic
