import FifteenReachAxes

/-!
左端和右端只在共享三臂上认一次颜色。桥段的标号固定在这个标架里。两点必须一边一个才可能留下非零，刻画完整二维表。
-/
namespace Xinghan.Marked.Contact.Span.Reach
open Q
variable {n : Nat}

open EndFilm

/-- The three identified arms can be read from either piece. Store them
    once, on the left. Repeated occurrences denote repeated dots. -/
inductive ShorePoint where
  | fromL (e : Core)
  | fromR (e : TailEdge)
  | fromH (color : Q)
  deriving DecidableEq, Repr

open ShorePoint

def chooseL : ShorePoint → List Core
  | fromL i => [i]
  | _ => []
def chooseR : ShorePoint → List TailEdge
  | fromR j => [j]
  | _ => []
def chooseH : ShorePoint → Q
  | fromH q => q
  | _ => 1

def leftSum (k : EndFilm) (l : List Core) :=
  sum2 (wl k) fun x y => product (l.map (atLeft k x y))

def rightSum (l : List TailEdge) :=
  sum4 wr fun u v z r => product (l.map (atRight u v z r))

def joint (x y : Q) := echo (x*(y*y))

def measure (k : EndFilm) (p q : ShorePoint) :=
  joint (leftSum k (chooseL p++chooseL q)*chooseH p*chooseH q)
    (rightSum (chooseR p++chooseR q))

theorem emptyL (k) : leftSum k []=0 := no_left k
theorem emptyR : rightSum []=0 := no_right
theorem pointL (k i) : leftSum k [i]=L k i := by
  simpa [leftSum,product] using singleL k i
theorem pointR (j) : rightSum [j]=R j := by
  simpa [rightSum,product] using singleR j

def lit : EndFilm → Bool
  | D => false
  | _ => true

def meets : ShorePoint → ShorePoint → Bool
  | fromL i,fromR j | fromR j,fromL i => zoneL i && zoneR j
  | _,_ => false

theorem cross (k i j) :
    joint (L k i) (R j) = if lit k && zoneL i && zoneR j then 1 else 0 := by
  unfold joint
  rw [reach_right]
  cases h : zoneR j
  · simp [echo]
  simp only [ite_true,Bool.and_true,show exp .a * exp .a=exp .b from rfl]
  obtain ⟨a,b,c⟩ := reach_left i
  cases k with
  | D => rcases a with e|e <;> rw [e] <;> rfl
  | C => simpa [lit] using b
  | S => simpa [lit] using c

theorem rule (k p q) :
    measure k p q=if lit k && meets p q then 1 else 0 := by
  have a (x : Q) : joint 0 x=0 := by simp [joint,echo]
  have b (x : Q) : joint x 0=0 := by simp [joint,echo]
  cases p <;> cases q <;>
    simp [measure,meets,chooseL,chooseR,chooseH,emptyL,emptyR,pointL,pointR,
      a,b,cross,Bool.and_assoc]

theorem lights (k : EndFilm) (p : lit k=true) :
    measure k (fromL 18) (fromR 22)=1 ∧ measure k (fromL 18) (fromR 26)=1 := by
  rw [rule,rule,p];decide

theorem same (p q : ShorePoint) : measure C p q=measure S p q := by
  rw [rule,rule];rfl

end Xinghan.Marked.Contact.Span.Reach
