import FifteenSectorSigned

/-!
把全体读数写成同一个清分母等式。只在度零时用常数 z 表示完整求值。没有把某一项或某一组非零当作总和非零。
-/
namespace Xinghan.Marked.Sector

/-- missing is χ(UV)/2.  thin counts marks off that surface.
    bias is the starting exponent of 1+t, flips its signed changes. -/
structure Row where
  missing : Int
  thin : Nat
  bias : Int
  flips : List Int

def Row.ready (r : Row) (p q : Nat) :=
  r.missing≤r.flips.length ∧ 0≤(p:Int)+r.thin-r.missing ∧
    0≤(q:Int)+r.bias+base r.flips

def Row.coeff (r : Row) (p q j : Nat) :=
  let k := ((p:Int)+r.thin-r.missing).toNat
  if k≤j then raw r.flips ((q:Int)+r.bias) (j-k) else false

def Row.keep (r : Row) : Bool :=
  decide (r.thin=0) && decide (r.missing=(r.flips.length:Int)) && need (sizes r.flips)

theorem keep_iff (r : Row) : r.keep=true ↔
    r.thin=0 ∧ r.missing=(r.flips.length:Int) ∧ ∀ d ∈ r.flips, d%2=1 := by
  simp [Row.keep,all_odd,sizes,odd_abs,and_assoc]

theorem leading_read (r : Row) (p q : Nat) (h : r.ready p q) :
    r.coeff p q p = r.keep := by
  obtain ⟨b,z,g⟩ := h
  unfold Row.coeff
  dsimp only
  apply Bool.eq_iff_iff.mpr
  rw [keep_iff]
  split
  · rw [first_signed _ _ _ g (by omega)]
    constructor
    · exact fun ⟨_,v⟩ => ⟨by omega,by omega,v⟩
    exact fun ⟨_,_,v⟩ => ⟨by omega,v⟩
  simp only [Bool.false_eq_true,false_iff]
  rintro ⟨_,_,_⟩;omega

def parity {α : Type} (f : α → Bool) : List α → Bool
  | [] => false
  | x::xs => f x ^^ parity f xs

theorem combine (rows : List Row) (p q : Nat) (h : ∀ r ∈ rows, r.ready p q) :
    parity (fun r => r.coeff p q p) rows = parity Row.keep rows := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    rw [parity,parity,leading_read _ _ _ (h r (by simp)),ih (fun s t => h s (by simp [t]))]

/-- Cleared identity for a degree-zero closed evaluation z. All j
    compare coefficients of t^j after multiplying by t^p (1+t)^q. -/
def cleared (rows : List Row) (p q : Nat) (z : Bool) :=
  ∀ j, parity (fun r => r.coeff p q j) rows =
    (if p≤j then z && pascal q (j-p) else false)

theorem origin {rows : List Row} {p q : Nat} {z : Bool}
    (h : ∀ r ∈ rows, r.ready p q) (a : cleared rows p q z) :
    z=parity Row.keep rows := by
  rw [← combine _ _ _ h,a]
  simp [pascal]

end Xinghan.Marked.Sector
