import FifteenDiamondSpike

/-!
把两个有区别的端口写成域上的两个单位。若想只留下同向者，可以加权相加两次单边实验。每一项只用一条实边。
-/
namespace Xinghan.Marked.Ports

open Q

structure Pair (E : Type) where
  left : E
  right : E
  power : P

variable {E : Type} {f : List (Star E)} {s : List E} {x y d c : E → P}
variable {a b e : E} {l r : List (Pair E)} {g : Pair E} {i j : P}

def Pair.ok (f : List (Star E)) (g : Pair E) := g.power ≠ .z ∧
  g.left ∈ edges f ∧ g.right ∈ edges f ∧
  ∀ x, Proper f x → x g.left ≠ x g.right

def Pair.delta (g : Pair E) (x : E → P) := x g.right + -x g.left

def Pair.phase (g : Pair E) (x : E → P) := exp (-(g.power * g.delta x))

def Pair.reading (g : Pair E) (x y : E → P) : Q :=
  if g.delta y = g.delta x then exp (g.power*y g.left) else 0

theorem splitter {h i j : P} (t : h ≠ .z) (a : i ≠ .z) (b : j ≠ .z) :
    (if i=j then (1:Q) else 0)=exp (h*i) + exp (-(h*j)) := by
  revert t a b
  cases h <;> cases i <;> cases j <;> decide

theorem nonconstant {g : Pair E} {x : E → P} (w : x g.left ≠ x g.right) :
    g.delta x ≠ .z := by
  intro t
  exact w ((cancelp _ _).mp t).symm

theorem Pair.resolve (t : g.power ≠ .z) (a : x g.left ≠ x g.right)
    (b : y g.left ≠ y g.right) :
    g.reading x y = exp (g.power*y g.right) + g.phase x * exp (g.power*y g.left) := by
  have h := congrArg (fun z => z * exp (g.power*y g.left))
    (splitter t (nonconstant (g:=g) b) (nonconstant (g:=g) a))
  have u : g.power*g.delta y + g.power*y g.left = g.power*y g.right := by
    rw [← distpr,Pair.delta,assocp,np,zp]
  rw [spread,← exp_add,u] at h
  unfold Pair.reading Pair.phase
  rw [← h]
  split <;> simp

def ok (f : List (Star E)) (l : List (Pair E)) := ∀ g∈l, g.ok f

def agrees (l : List (Pair E)) (x y : E → P) := ∀ g∈l, g.delta y = g.delta x

def glue : List (Pair E) → P
  | [] => .z
  | g::l => g.power + glue l

def price : List (Pair E) → Nat
  | [] => 0
  | g::l => dots g.power + price l

theorem mod_price (l : List (Pair E)) : price l % 3 = dots (glue l) := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    rw [price,glue,Nat.add_mod,ih]
    cases g.power <;> cases glue l <;> rfl

end Xinghan.Marked.Ports
