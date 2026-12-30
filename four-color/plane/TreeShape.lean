import SpinGap

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

/-- Plane binary bracketings. Positions count internal nodes. -/
inductive Shape where
  | leaf
  | fork (l r : Shape)
deriving DecidableEq, Repr

open Shape

def slots : Shape → Type
  | leaf => Empty
  | fork l r => Option (slots l ⊕ slots r)

abbrev Field (T : Shape) := slots T → Digit

def deg : Shape → ℕ
  | leaf => 0
  | fork l r => deg l + 1 + deg r

variable {l r T : Shape} {a b : Digit}

def lhs (x : Field (fork l r)) : Field l := fun i => x (some (.inl i))
def rhs (x : Field (fork l r)) : Field r := fun i => x (some (.inr i))
def pivot (x : Field (fork l r)) : Digit := x none

def put (p : Field l) (a : Digit) (q : Field r) : Field (fork l r)
  | none => a
  | some (.inl i) => p i
  | some (.inr i) => q i

lemma ext_field {x y : Field (fork l r)}
    (h : lhs x = lhs y) (e : pivot x = pivot y) (k : rhs x = rhs y) : x = y := by
  funext i
  rcases i with _|⟨i|i⟩
  · exact e
  · exact congrFun h i
  · exact congrFun k i

lemma extract (p : Field l) (a : Digit) (q : Field r) :
    lhs (put p a q) = p ∧ pivot (put p a q) = a ∧ rhs (put p a q) = q :=
  ⟨rfl,rfl,rfl⟩

lemma eta_put (x : Field (fork l r)) : put (lhs x) (pivot x) (rhs x) = x :=
  ext_field rfl rfl rfl

def alive (x : Field T) := ∀ i, x i ≠ 0

lemma alive_iff (x : Field (fork l r)) :
    alive x ↔ alive (lhs x) ∧ pivot x ≠ 0 ∧ alive (rhs x) := by
  constructor
  · intro h
    exact ⟨fun i => h (some (.inl i)),h none,fun i => h (some (.inr i))⟩
  rintro ⟨u,v,w⟩ i
  rcases i with _|⟨i|i⟩
  · exact v
  · exact u i
  · exact w i

def fringeL : (T : Shape) → Field T → Digit
  | leaf, _ => 0
  | fork l _, x => pivot x + fringeL l (lhs x)

def fringeR : (T : Shape) → Field T → Digit
  | leaf, _ => 0
  | fork _ r, x => pivot x + fringeR r (rhs x)

def cross (x : Field (fork l r)) :=
  fringeR l (lhs x) + pivot x + fringeL r (rhs x)

/-- Vertex values are not required to be nonzero while changing chart. -/
def gap : (T : Shape) → Field T → Field T
  | leaf, x => x
  | fork l r, x => put (gap l (lhs x)) (cross x) (gap r (rhs x))

def undo : (T : Shape) → Field T → Field T
  | leaf, x => x
  | fork l r, x =>
    let u := undo l (lhs x)
    let v := undo r (rhs x)
    put u (pivot x - fringeR l u - fringeL r v) v

end Canopy

end Xinghan.Plane
