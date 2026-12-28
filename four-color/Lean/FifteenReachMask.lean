import FifteenFrameMove

/-!
两端以三臂 4、0、8 归一化。实边表直接来自圆盘变量消元，按起始盘和横档的成对因子重排。D、C、S 是三份不同左侧操作。
-/
namespace Xinghan.Marked.Contact.Span.Reach
open Q
variable {n : Nat}

inductive EndFilm where
  | D | C | S
  deriving DecidableEq, Repr

open EndFilm
abbrev TailEdge := Fin 39
abbrev NearEdge := Fin 18

def darkRows : List Nat := [2,2,4,6,1,2,6,4,3,2,6,4,1,6,4,3,2,2,8,10,2,10,8,2,10,8,10,8,2,2,8,2,10,2,8,10]
def commonRows : List Nat := [2,5,1,4,1,5,3,6,3,2,3,6,6,4,1,4,5,5,8,13,5,13,8,5,13,8,13,8,5,5,13,5,8,5,13,8]
def splitRows : List Nat := [2,2,1,3,1,1,3,2,3,1,3,2,2,3,1,3,1,2,8,6,1,9,8,2,9,4,6,4,1,14,8,13,9,2,4,6]
def farRows : List Nat := [2,5,3,1,1,8,1,3,3,15,11,4,11,11,4,4,2,2,16,18,15,18,32,15,47,32,47,16,50,2,18,15,32,63,47,16,32,47,15]

def lmask (u : EndFilm) (e : Core) : Nat :=
  ((match u with | D => darkRows | C => commonRows | S => splitRows) : List Nat)[e.val]'(by
    cases u <;> exact e.isLt)

def rmask (e : TailEdge) : Nat := farRows[e.val]'e.isLt

def col (a : Nat) (x : Q) (k : Nat) : Q := if k.testBit a then x else 0

def form (l : List Q) (k : Nat) : Q :=
  (l.zipIdx.map fun a => col a.2 a.1 k).foldl (· + ·) 0

def left (x y : Q) := [1,exp .a,x,y]
def right (u v z r : Q) := [1,exp .a,u,v,z,r]

def atLeft (u : EndFilm) (x y : Q) (e : Core) := form (left x y) (lmask u e)
def atRight (p t z r : Q) (e : TailEdge) := form (right p t z r) (rmask e)

def pair (x w : Q) := [x,x+w]

def lf : EndFilm → Q → Q → List Q
  | D,x,y => pair y (exp .a) ++ [exp .a,x,1,exp .b,1,x+exp .a,x+exp .a,exp .a]
  | C,x,y => pair y (1+x) ++ [exp .b,1,1+x,exp .a+x,exp .a,x,exp .a,1+x]
  | S,x,y => pair x (exp .a) ++ pair y 1 ++ pair (1+x+y) (exp .b) ++ [1,exp .a,exp .b,exp .b]

def shade (u v : Q) := exp .b+u+v

def rf (u v z r : Q) : List Q :=
  let a := shade u v
  pair z (exp .a) ++ pair r a ++ pair (exp .a+z+r) (exp .a+a) ++
    [exp .a,1,exp .b+v,a,exp .b,v,u,1+u,a]

def lcols : EndFilm → List Nat
  | D => [8,10,2,4,1,3,1,6,6,2]
  | C => [8,13,3,1,5,6,2,4,2,5]
  | S => [4,6,8,9,13,14,1,2,3,3]

def rcols := [16,18,32,47,50,63,2,1,11,15,3,8,4,5,15]

theorem lf_eq (u x y) : (lcols u).map (form (left x y))=lf u x y := by
  cases u <;> rcases x with _|(_|_|_) <;> rcases y with _|(_|_|_) <;> rfl

theorem nearLeft (u : EndFilm) (e : NearEdge) :
    (lmask u ⟨e.val,by omega⟩).testBit 3=false ∧
      (u=S → (lmask u ⟨e.val,by omega⟩).testBit 2=false) := by
  revert e;cases u <;> decide

theorem nearRight (e : NearEdge) :
    (rmask ⟨e.val,by omega⟩).testBit 4=false ∧ (rmask ⟨e.val,by omega⟩).testBit 5=false := by
  revert e;decide


theorem read_right (u v z r : Q) (k : Nat) :
    form (right u v z r) k=
    0+col 0 1 k+col 1 (exp .a) k+col 2 u k+col 3 v k+col 4 z k+col 5 r k := rfl

theorem read_left (x y : Q) (k : Nat) :
    form (left x y) k=0+col 0 1 k+col 1 (exp .a) k+col 2 x k+col 3 y k := rfl

theorem rf_eq (u v z r : Q) :
    rcols.map (form (right u v z r))=rf u v z r := by
  simp [rcols,rf,pair,shade,read_right,col,Nat.testBit,show (1:Q)+exp .a=exp .b by rfl]
  refine ⟨plusQ _ _,plusQ _ _,?_⟩
  rw [assocQ (exp .a) z r,swapAdd (exp .a) _ (exp .a),doubleQ,zero_add,plusQ (z+r),assocQ _ z r]

end Xinghan.Marked.Contact.Span.Reach
