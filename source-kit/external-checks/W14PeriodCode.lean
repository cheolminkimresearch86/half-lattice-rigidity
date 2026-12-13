module

public import W14FinalThreshold

meta import W14FinalThreshold

@[expose] public section

/-! Exact symbolic output for effective periodization. Even modest inputs
produce enormous exponents in the one-point count threshold. The integer pair
(a,b) denotes a if b is zero and max a (3^(b-1)) otherwise. The procedure
computes these two integers without allocating the power. -/
namespace Work2.Arithmetic.CountBridge
open Work2.Arithmetic Work2.W8

abbrev FloorCode := ℕ × ℕ

def expPart : ℕ → ℕ
  | 0 => 0
  | n+1 => 3^n

def decode (p : FloorCode) : ℕ := max p.1 (expPart p.2)
def literal (n : ℕ) : FloorCode := (n,0)
def combine (p q : FloorCode) : FloorCode := (max p.1 q.1,max p.2 q.2)

theorem decode_literal (n : ℕ) : decode (literal n) = n := by
  simp [decode,literal,expPart]

theorem decode_combine (p q : FloorCode) : decode (combine p q) = max (decode p) (decode q) := by
  have hm : Monotone expPart := by
    intro a b hab
    cases a with
    | zero => exact Nat.zero_le _
    | succ a =>
      cases b with
      | zero => omega
      | succ b => exact Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : a ≤ b)
  simp only [decode,combine,hm.map_max]
  omega

def countCode (e : ℚ) : FloorCode :=
  (⌈100000000000000/e⌉₊^2,countExponent e*2+1)

theorem decode_count (e : ℚ) : decode (countCode e) = countPeriodCutoff e := by
  simp only [decode,countCode,expPart,pow_mul,countPeriodCutoff,countHeightCutoff]
  have hm : Monotone (fun n : ℕ => n^2) := fun _ _ h => Nat.pow_le_pow_left h _
  exact hm.map_max.symm

def oneCode (K e : ℚ) : FloorCode :=
  combine (literal 1) (combine (countCode (e/(2*(4*K+1))))
    (literal (schwartzCutoffQ 1 (periodD 1 K) (e/2))))

theorem decode_one (K e : ℚ) : decode (oneCode K e) = signedOneCutoff K e := by
  simp only [oneCode,decode_combine,decode_literal,decode_count,signedOneCutoff]

def selectedCode (ε : ℚ) (K : CertificateTag → ℚ) (N : CertificateTag → ℕ)
    (i : CertificateTag) : FloorCode :=
  if i.order=1 then oneCode (K i) (accuracyQ (ε/400)/2) else literal (N i)

theorem decode_selected (ε : ℚ) (K : CertificateTag → ℚ) (N : CertificateTag → ℕ)
    (i : CertificateTag) :
    decode (selectedCode ε K N i) = selectedSignedCutoff ε K N i := by
  by_cases h : i.order=1 <;> simp [selectedCode,selectedSignedCutoff,h,decode_one,decode_literal]

def codeRows (ε : ℚ) (K : CertificateTag → ℚ) (N : CertificateTag → ℕ) (base : ℕ) :
    List CertificateTag → FloorCode
  | [] => literal (max 2 base)
  | i::is => combine (combine (selectedCode ε K N i)
    (literal (schwartzCutoffQ i.order (periodD i.order (K i)) (accuracyQ (ε/400)/2))))
    (codeRows ε K N base is)

theorem decode_rows (ε : ℚ) (K : CertificateTag → ℚ) (N : CertificateTag → ℕ) (base : ℕ)
    (is : List CertificateTag) :
    decode (codeRows ε K N base is) =
    certificateCutoffQ (is.map (fun i => (i.order,periodD i.order (K i),selectedSignedCutoff ε K N i)))
      (accuracyQ (ε/400)) base := by
  induction is with
  | nil => simp only [codeRows,decode_literal,List.map_nil,certificateCutoffQ]
  | cons i is ih =>
    simp only [codeRows,decode_combine,decode_literal,decode_selected,ih,
      List.map_cons,certificateCutoffQ]

def rationalPeriodCode (ε : ℚ) (N : CertificateTag → ℕ) (L : ℕ) : FloorCode :=
  if ε≤25 then
    let M := periodRadiusQ ε
    let K := rationalProbeK (ε/400)
    combine (literal (actualShortCutoff (ε/4)))
      (codeRows ε K N (endpointCutoffQ signedCellBoundQ M (M⁻¹^2)) certificateTags)
  else literal (largeSignedFloor L)

theorem rational_period_code_spec (ε : ℚ) (N : CertificateTag → ℕ) (L : ℕ) :
    decode (rationalPeriodCode ε N L) = rationalPeriodFloor ε N L := by
  by_cases h : ε≤25
  · simp only [rationalPeriodCode,rationalPeriodFloor,ite_eq_left h,
      decode_combine,decode_literal,decode_rows]
    rfl
  · simp only [rationalPeriodCode,rationalPeriodFloor,ite_eq_right h,decode_literal]

/- Execution check only. The unit entries for the higher-order thresholds
are sample input values and no assertion is made about their adequacy. -/
#eval let p := rationalPeriodCode 1 (fun _ => 1) 1; (p.1.log2,p.2.log2)
#eval let p := rationalPeriodCode 26 (fun _ => 1) 1; (p.1.log2,p.2.log2)
#print axioms rational_period_code_spec
end Work2.Arithmetic.CountBridge
