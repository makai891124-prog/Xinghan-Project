import FifteenOriginMark
import FourteenOriginAtlasResult

/-!
回到十二种具体视角和两片区域。把两个象限符号写成 (y,x+y)。居中要求 x 相同且 y 不同。两侧位置由 x、y 与另一头的 y 决定。
-/
namespace Xinghan.Marked.Meeting

open Xinghan.Reduction Xinghan.Joint
open Xinghan.Boundary (Color)
open Xinghan.Ten (Face)
open MovingOrigin (Place Chart)

variable {S : Type} {G : Graph S} {p q f r : S → Bool} {fs : List (Face S)}
variable {v w : S → S → Bool} {i j k a b : S} {s : List S}

def classBit (c : Color) := c.1 ^^ c.2
def sign (x y : Bool) : Color := (y,x ^^ y)

theorem back (c : Color) : sign (classBit c) c.1 = c := by
  rcases c with ⟨_|_,_|_⟩ <;> rfl

theorem class_read (x y : Bool) : classBit (sign x y) = x := by
  cases x <;> cases y <;> rfl

theorem sign_ne (x y z t : Bool) :
    sign x y ≠ sign z t ↔ x=z → y ≠ t := by
  cases x <;> cases y <;> cases z <;> cases t <;> decide

def isSide (t : Place) := decide (t ≠ .middle)

theorem on_pair (z : Chart) :
    isSide z.pos = (classBit (MovingOrigin.pair z).1 ^^ classBit (MovingOrigin.pair z).2) := by
  rcases z with ⟨_|_|_,_|_,_|_⟩ <;> rfl

theorem at_edge {c d : Color} (h : c≠d) :
    isSide (MovingOrigin.place c d) = (classBit c ^^ classBit d) := by
  have l := on_pair (MovingOrigin.choose c d)
  rw [MovingOrigin.forward h] at l
  exact l

def chooseAt (p q : S → Bool) (i j : S) :=
  MovingOrigin.choose (sign (p i) (q i)) (sign (p j) (q j))

def direction (p q : S → Bool) (i j : S) := p i ^^ q i ^^ q j

theorem side_read (h : p i ≠ p j) :
    (chooseAt p q i j).pos = if direction p q i j then .plus else .minus := by
  have eq (a b c d : Bool) (t : a≠b) :
      (MovingOrigin.choose (sign a c) (sign b d)).pos =
        if a ^^ c ^^ d then Place.plus else Place.minus := by
    cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | contradiction
  exact eq _ _ _ _ h

theorem diagonal (g : p i = p j) (k : q i ≠ q j) :
    (chooseAt p q i j).pos = .middle := by
  rw [chooseAt,g]
  cases l : q i <;> cases m : q j <;> simp [l,m] at k
  all_goals cases p j <;> rfl

theorem patch {d : Int} {x y : MovingOrigin.Point}
    (e : p i=p j → q i≠q j) (u : MovingOrigin.upper d x) (b : MovingOrigin.lower d y) :
    (MovingOrigin.report d (chooseAt p q i j) x,MovingOrigin.report d (chooseAt p q i j) y)
      = (sign (p i) (q i),sign (p j) (q j)) :=
  (MovingOrigin.whole _ u b).trans (MovingOrigin.forward ((sign_ne _ _ _ _).mpr e))

end Xinghan.Marked.Meeting
