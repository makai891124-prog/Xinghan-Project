import FifteenSelectorLower

/-!
三个直接给出的短词对。在相同的半数阈值下，分别覆盖 n=3 和两种奇数余数的起点。Lean 只展开这三份固定见证。
-/
namespace Xinghan.Marked.Selector

open Recall
variable {p q r n k l i a b : Nat} {w v t u : History} {x y : Bool}

theorem same_early (a : w.length≤r) (b : w.length≤l) (p q : Nat) (x : Bool) :
    showNow p q r x w=showNow p q l x w := by
  have v : width r w=width l w := by unfold width;omega
  have z : lows r w=lows l w := by
    rw [lows,lows,List.take_of_length_le (by rwa [jump_len]),
      List.take_of_length_le (by rwa [jump_len])]
  rw [showNow,showNow,keep,keep,rank,rank,v,z]

theorem short_record (a : w.length≤r+1) (b : w.length≤l+1) (p q : Nat) :
    record p q r w=record p q l w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.length_cons] at a b
    change showNow p q r x w :: record p q r w =
      showNow p q l x w :: record p q l w
    rw [same_early (by omega : w.length≤r) (by omega : w.length≤l),
        ih (by omega) (by omega)]

def fiveA : History := [true,true,true,true,false,true]
def fiveB : History := [true,true,false,true,false,true]
def sevenA : History := [true,true,true,true,false,false,true,false,true,true]
def sevenB : History := [true,true,false,true,false,false,true,false,true,true]
def threeA : History := [true,true,false,true,false,false]
def threeB : History := [false,true,false,true,false,false]

theorem five_words (h : 5≤r) : record 1 2 r fiveA=record 1 2 r fiveB := by
  have a : fiveA.length=6 := rfl
  have b : fiveB.length=6 := rfl
  rw [short_record (by omega : fiveA.length≤r+1) (by decide : fiveA.length≤5+1),
    short_record (by omega : fiveB.length≤r+1) (by decide : fiveB.length≤5+1)]
  decide

theorem seven_words (h : 9≤r) : record 1 2 r sevenA=record 1 2 r sevenB := by
  have a : sevenA.length=10 := rfl
  have b : sevenB.length=10 := rfl
  rw [short_record (by omega : sevenA.length≤r+1) (by decide : sevenA.length≤9+1),
    short_record (by omega : sevenB.length≤r+1) (by decide : sevenB.length≤9+1)]
  decide

theorem three_words (h : 5≤r) : Failure 3 1 2 r 6 := by
  refine ⟨threeA,threeB,rfl,rfl,?_,by unfold Home;decide,by unfold Home;decide⟩
  have a : threeA.length=6 := rfl
  have b : threeB.length=6 := rfl
  rw [short_record (by omega : threeA.length≤r+1) (by decide : threeA.length≤5+1),
    short_record (by omega : threeB.length≤r+1) (by decide : threeB.length≤5+1)]
  decide

end Xinghan.Marked.Selector
