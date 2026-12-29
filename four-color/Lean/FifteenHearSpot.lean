import FifteenHearPartners

/-!
每一题仍要经过全图。让未换的位置在两次回答中抵消，真正得到第二位或第三位的一项局部读数。
-/
namespace Xinghan.Marked.Listen.Hear

open Q DASFoundations

variable {q x y : State} {r i j k t u : P}
open Tree
variable {s : Rule}

def twin (r u v : P) : State := ⟨r,u,u,u,v⟩

def point (r u v : P) (z : Bool) : State :=
  if z then ⟨r,u,u,v,.z⟩ else ⟨r,u,v,u,.z⟩

theorem uniform (a : r=x.total) (u : P) :
    lamp (twin r u .z) x=(block x u ^^ side .z x.third) := by
  rw [same_group (q:=twin r u .z) a]
  simp only [twin,measure,block,Bool.xor_assoc]

theorem plain (a : r=x.total) (u : P) (k : Shut x) (p : block x u=true) :
    lamp (twin r u .z) x=false := by
  rw [uniform a,k.1,p]; rfl

theorem moved_one (a : r=x.total) (u v : P) (z : Bool) :
    (lamp (twin r u .z) x ^^ lamp (point r u v z) x) =
    (side u (spot x z) ^^ side v (spot x z)) := by
  have f (a b c : Bool) : ((a ^^ b) ^^ (a ^^ c)) = (b ^^ c) := by
    cases a <;> cases b <;> cases c <;> decide
  have g (a b c : Bool) : ((b ^^ a) ^^ (c ^^ a)) = (b ^^ c) := by
    rw [Bool.xor_comm b,Bool.xor_comm c,f]
  have b : (point r u v z).total=x.total := by cases z <;> exact a
  rw [same_group (q:=twin r u .z) a,same_group b]
  cases z <;> simp only [measure,point,twin,spot,ite_true,ite_false,Bool.false_eq_true,f,g]

theorem notched (a : r=x.total) (h : Shut x) (t : P) (z : Bool) :
    lamp (point r .z t z) x=notch t (spot x z) := by
  have b := moved_one a .z t z
  rwa [plain a _ h h.2,Bool.false_xor] at b

theorem looked (a : r=x.total) (h : balanced t x) (z : Bool) :
    lamp (point r t (other t) z) x=side .z (spot x z) := by
  have b := moved_one a t (other t) z
  rwa [plain a _ h.1 h.2.2,Bool.false_xor,swap_bit _ _ h.2.1] at b

end Xinghan.Marked.Listen.Hear
