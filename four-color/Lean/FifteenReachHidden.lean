import FifteenReachSeam

/-!
一张图上两种亮的左端乘以每段的两种选择。整个两点读数表相同，一份归一化的相容颜色却能恢复全部选择，因而不同选择不能共享。
-/
namespace Xinghan.Marked.Contact.Span.Reach
open Q
variable {n : Nat}

open EndFilm

abbrev State (n : Nat) := Bool × Word n

def typeOf (t : Bool) : EndFilm := if t then S else C

/-- Right-arm names that are identified with existing edges are aliases. -/
inductive Address (n : Nat) where
  | a (e : Core)
  | b (e : TailEdge)
  | h (i : Fin n) (e : Slot)
  deriving DecidableEq, Repr

def atPoint (w : Word n) : Address n → ShorePoint
  | .a i => .fromL i
  | .b j => .fromR j
  | .h i e => .fromH (output (w i) e)

def observed (s : State n) (a b : Address n) :=
  measure (typeOf s.1) (atPoint s.2 a) (atPoint s.2 b)

theorem indistinguishable (s t : State n) (a b : Address n) :
    observed s a b=observed t a b := by
  have l (x : Bool) : lit (typeOf x)=true := by cases x <;> rfl
  unfold observed
  rw [rule,rule,l,l]
  cases a <;> cases b <;> rfl

theorem core_bit (u : Bool) (x y : Q) (h : compatible (lf (typeOf u) x y)) :
    atLeft (typeOf u) x y 5=if u then 1 else exp .a := by
  cases u
  · have z : x=exp .b := by
      rcases x with _|(_|_|_)
      · exact (h (by simp [typeOf,lf,show Q.dark=0 by rfl])).elim
      · exact (h (by simp [typeOf,lf,show exp .z=(1:Q) from rfl])).elim
      · exact (h (by simp [typeOf,lf])).elim
      rfl
    subst x
    rw [atLeft,read_left,show lmask (typeOf false) 5=5 from rfl]
    simp [col,Nat.testBit];rfl
  rw [atLeft,read_left,show lmask (typeOf true) 5=1 from rfl]
  simp [col,Nat.testBit]

theorem position (u : Bool) :
    output u 4=if u then 1 else exp .a := by cases u <;> rfl

/-- Necessary restrictions of every normalized compatible coloring, enough
    for disjointness. No assumption of existence of a coloring is used. -/
def agrees (s : State n) (c : Address n → Q) :=
  (∃ x y, compatible (lf (typeOf s.1) x y) ∧ ∀ i, c (.a i)=atLeft (typeOf s.1) x y i) ∧
    (∀ i h, c (.h i h)=output (s.2 i) h)

def identify (c : Address n → Q) : State n :=
  (decide (c (.a 5)=1),fun i => decide (c (.h i 4)=1))

theorem recognize {s : State n} {c} (h : agrees s c) : identify c=s := by
  obtain ⟨⟨x,y,g,t⟩,b⟩ := h
  have bit (v : Bool) : decide ((if v then (1:Q) else exp .a)=1)=v := by cases v <;> rfl
  apply Prod.ext
  · simp only [identify,t,core_bit _ _ _ g,bit]
  funext i
  simp only [identify,b,position,bit]

theorem disjoint {s t : State n} {c} (h : agrees s c) (g : agrees t c) : s=t :=
  (recognize h).symm.trans (recognize g)

theorem light (s : State n) :
    observed s (.a 18) (.b (chosen n))=1 := by
  have a : lit (typeOf s.1)=true := by cases s.1 <;> rfl
  exact (choose_right _ a n).1

end Xinghan.Marked.Contact.Span.Reach
