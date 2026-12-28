import FifteenJetPick

/-!
选出的实际标签通过所有顶点，且三臂接口相等。三张按局部编号写下的星表在独立脚本中逐项对照。
-/
namespace Xinghan.Marked.Contact.Span.Reach.Tangent
open Q
variable {n : Nat}

open EndFilm

def Xstars : List (Star Core) := [(4,0,8),(8,5,12),(12,9,15),(15,1,4),(0,2,6),(16,7,6),(5,7,10),(20,11,10),(9,11,13),(23,14,13),(1,14,3),(17,2,3),(16,18,21),(28,22,21),(20,22,24),(31,25,24),(23,25,26),(33,27,26),(17,27,19),(29,18,19),(32,28,30),(34,31,32),(35,33,34),(30,29,35)]
def Ystars : List (Star TailEdge) := [(4,0,8),(8,5,12),(12,9,15),(15,1,4),(0,2,6),(16,7,6),(5,7,10),(20,11,10),(9,11,13),(23,14,13),(1,14,3),(17,2,3),(16,18,21),(28,22,21),(20,22,24),(31,25,24),(23,36,26),(33,27,26),(17,27,19),(29,18,19),(32,28,30),(34,31,32),(35,33,37),(30,29,35),(38,37,36),(38,25,34)]
def Hstars : List (Star Pin) := [(2,0,5),(5,4,8),(8,7,11),(11,10,13),(13,1,2),(6,0,3),(9,4,6),(12,7,9),(14,10,12),(3,1,14)]

def namedL (k : EndFilm) (i : Core) := xL k i (chooseL k)
def namedR (j : TailEdge) := xR j chooseR * xR j chooseR

def tested {T : Type} (f : T → Q) (v : Star T) : Bool :=
  let x := f v.1
  let y := f v.2.1
  let z := f v.2.2
  decide (x≠0 ∧ y≠0 ∧ z≠0 ∧ x≠y ∧ y≠z ∧ z≠x)

theorem chosenL (k : EndFilm) : chooseL k=match k with
    | D => (1,1)
    | C => (c,1)
    | S => (1,b) := by cases k <;> rfl

theorem chosenR : chooseR=(b,b,1,1) := by rfl

theorem validL (k : EndFilm) : Xstars.all (tested (namedL k))=true := by
  unfold namedL;rw [chosenL];cases k <;> rfl

theorem validR : Ystars.all (tested namedR)=true := by
  unfold namedR;rw [chosenR];rfl

theorem validH (u : Bool) : Hstars.all (tested (label u))=true := by cases u <;> rfl

def aligned {T : Type} (f : T → Q) (e : Star T) :=
  (f e.1, f e.2.1, f e.2.2)=(1,b,c)

theorem ports (k : EndFilm) (w : Word n) : aligned (namedL k) (4,0,8) ∧
    aligned namedR (4,8,0) ∧ ∀ i, aligned (label (w i)) (2,5,0) ∧
      aligned (label (w i)) (4,6,9) := by
  refine ⟨?_,?_,fun i => matching (w i)⟩
  · unfold namedL; rw [chosenL]; cases k <;> rfl
  unfold namedR;rw [chosenR];rfl

end Xinghan.Marked.Contact.Span.Reach.Tangent
