import FifteenSelectorAmbiguous

/-!
不改主记录。两种下一步都发同一空记号时再给一位，其余时刻不给。接收方从旧历史算出何时读一位，不另传位点表。仅证明正确报文的还原。
-/
namespace Xinghan.Marked.Selector

open Recall
variable {p q r n k l i a b : Nat} {w v t u : History} {x y : Bool}

/-- The receiver can determine whether to read one more bit from the reconstructed past. -/
def need (p q r : Nat) (w : History) :=
  decide (q*(1+lows r w) ≤ p*width r w)

def extra (p q r : Nat) (x : Bool) (w : History) :=
  if need p q r w then [x] else []

theorem required : need p q r w=true ↔ ambiguous p q r w := by simp [need,ambiguous]

theorem one_more (h : 0<n) {α : Type} (side : Bool → α)
    (t : ∀ x y, showNow p q r x w=showNow p q r y w → side x=side y →
       Same n (x::w) (y::w)) (e : ambiguous p q r w) :
    side false≠side true := fun z => distinguish h w (t _ _ (two.mpr e) z)

theorem bare (a : ¬ambiguous p q r w) : ∀ x, extra p q r x w=[] := by
  have r := mt required.mp a
  intro x
  exact ite_eq_right r

def send (p q r : Nat) : History → List (Option Bool) × History
  | [] => ([],[])
  | x::w => let z := send p q r w
            (z.1 ++ [showNow p q r x w], z.2 ++ extra p q r x w)

theorem channel (p q r : Nat) (w : History) : (send p q r w).1=(record p q r w).reverse := by
  induction w with
  | nil => rfl
  | cons x w ih => rw [record,List.reverse_cons,send];simp only [ih]

def parse (p q r : Nat) : List (Option Bool) → History → History → History × History
  | [],bits,w => (w,bits)
  | t::ts,bits,w =>
    if need p q r w then parse p q r ts bits.tail (bits.headD false :: w)
    else parse p q r ts bits (decide (t≠showNow p q r false w) :: w)

theorem predicted (h : need p q r w≠true) (x : Bool) :
    decide (showNow p q r x w≠showNow p q r false w)=x := by
  cases x
  · simp
  have t : showNow p q r true w≠showNow p q r false w :=
    fun f => h (required.mpr (two.mp f.symm))
  simp [t]

theorem consume (p q r : Nat) (w : History) (ts : List (Option Bool)) (bits : History) :
    parse p q r ((send p q r w).1++ts) ((send p q r w).2++bits) [] =
    parse p q r ts bits w := by
  induction w generalizing ts bits with
  | nil => rfl
  | cons x w ih =>
    simp only [send,List.append_assoc,List.singleton_append]
    rw [ih,parse]
    by_cases h : need p q r w=true
    · rw [ite_eq_left h,extra,ite_eq_left h];rfl
    rw [ite_eq_right h,extra,ite_eq_right h,List.nil_append,predicted h]

theorem recovers (p q r : Nat) (w : History) :
    parse p q r (send p q r w).1 (send p q r w).2 []=(w,[]) := by
  simpa [parse] using consume p q r w [] []

end Xinghan.Marked.Selector
