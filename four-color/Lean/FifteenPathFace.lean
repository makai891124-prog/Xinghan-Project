import FifteenPathParity
import FifteenFrameMove

/-!
在八方向核心的实际位置表上验证同面所需的读数。旧边号前十八位与可动端相遇，或是两个同奇偶的可动端相遇。具体面序见书面拼接与复算。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Local
open Q
variable {n : Nat}

open Compass Edge
variable {f : Face}

/-- The only locality information needed in the lower bound.
    Realizability of a pair of faces is not posited here. -/
def narrow : Tag n → Tag n → Prop
  | .fixed _,.fixed _ => True
  | .fixed a,.swap _ _ => a.val<18
  | .swap _ _,.fixed a => a.val<18
  | .swap i _,.swap j _ => i.val%2=j.val%2

def within (q : Query n) := narrow (site q.1) (site q.2)

theorem shadow (h : Compass.parity f=false) (a : Core) (p : a.val<18) (u : Bool) :
    Compass.grid f a (Compass.arm u)=false := by
  have k : ∀ f, Compass.parity f=false → ∀ a : Core, a.val<18 → ∀ u, Compass.grid f a (Compass.arm u)=false := by
    set_option maxRecDepth 4096 in
      decide
  exact k f h a p u

theorem silent (h : Compass.parity f=false) (w v : Word n) {q : Query n} (y : within q) :
    Compass.read (f,w) q=Compass.read (f,v) q := by
  unfold within at y
  simp only [Compass.read,matches_site]
  generalize site q.1=a at *
  generalize site q.2=b at *
  cases a <;> cases b
  · rfl
  · exact (shadow h _ y _).trans (shadow h _ y _).symm
  · rw [Compass.symmetric,Compass.symmetric _ _ (ref v _)]
    exact (shadow h _ y _).trans (shadow h _ y _).symm
  simp only [ref]
  unfold Compass.arm at *
  have k (x y : Bool) : Compass.grid f (selectArm (4:Core) 8 x) (selectArm (4:Core) 8 y)=false :=
    (Compass.gate f x y).trans (by rw [h];rfl)
  rw [k,k]

def phase (f : Face) := (Compass.grid f 0 2,Compass.grid f 0 3,Compass.grid f 2 19,Compass.grid f 16 19)

theorem tags (f g : Face) (h : phase f=phase g) : f=g := by
  revert h f g
  decide

theorem one_look (f : Face) :
    Compass.grid f 4 4=Compass.parity f ∧ Compass.grid f 22 22=(!Compass.parity f) := by
  revert f;decide

def letter (i : Fin n) : Query n := (next i 4,next i 2)
def across (i j : Fin n) : Query n := (next i 9,next j 8)

theorem letter_read (p : Compass.parity f=true) (w : Word n) (i : Fin n) :
    Compass.read (f,w) (letter i)=w i := by
  have h (a b : Bool) : Compass.grid f (returnTo a 4) (returnTo b 2)=a := by
    revert a b p f
    decide
  exact h _ _

theorem across_read (p : Compass.parity f=true) (w : Word n) (i j : Fin n) :
    Compass.read (f,w) (across i j)=(!(w i ^^ w j)) := by
  have h (a b : Bool) : Compass.grid f (returnTo a 9) (returnTo b 8)=(!(a ^^ b)) := by
    revert a b p f
    decide
  exact h _ _

end Xinghan.Marked.Contact.Span.Echo.Local
