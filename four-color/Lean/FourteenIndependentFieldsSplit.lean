import FourteenIndependentFieldsTranslate

/-! 将辅助量拆为两个独立的场。第一位相同和第一位不同的边，分别只读其中一个。 -/

namespace Xinghan.Joint.IndependentFields

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Relative (one)
open Xinghan.Fixed (switchCube raiseBit cube_off cube_matches)
open Xinghan.SignCube (sum_add sum_swap sum_scale sum_zero)

variable {X Y' : Type} {xs : List X} {f g : X → Int} {p q t : V → Bool}

open SignedSum

variable {r u : V → Bool}


def coupling (p q : V → Bool) (x : V) := p x && q x

def across (E : List (Edge V)) (p r : V → Bool) :=
  ∀ x y, (x,y) ∈ E → p x ≠ p y → r x ≠ r y

def along (E : List (Edge V)) (p r : V → Bool) :=
  ∀ x y, (x,y) ∈ E → p x = p y → r x ≠ r y

theorem same : along E p r ↔ proper E p r := by
  simp only [along,proper,label,ne_eq,Prod.mk.injEq,not_and]

theorem separate (p q r : V → Bool) (x y : V) :
    equation p q (shift (coupling p q) r) x y % 2 = 0 ↔
      ((p x = p y → r x ≠ r y) ∧ (p x ≠ p y → shift r q x ≠ shift r q y)) := by
  have a (u w : Bool) : u ≠ w ↔ (one u + one w) % 2 = 1 := (distinct u w).symm
  have h := xor_read (r x) (q x)
  have k := xor_read (r y) (q y)
  cases i : p x <;> cases j : p y <;>
    simp [equation,atEnd,ones,opposite,shift,coupling,i,j,show one false = 0 from rfl,
      show one true = 1 from rfl,a,Bool.xor_comm (q x) (r x),Bool.xor_comm (q y) (r y)] <;> omega

theorem split (p q r : V → Bool) (E : List (Edge V)) :
    evenEdges E (equation p q (shift (coupling p q) r)) ↔
      proper E p r ∧ across E p (shift r q) := by
  rw [← same]
  simp only [evenEdges,separate,along,across,forall_and]

noncomputable def completions (s : List V) (E : List (Edge V)) (p : V → Bool) :=
  acc (switchCube s) (fun r => mark (proper E p r))

noncomputable def crossCount (s : List V) (E : List (Edge V)) (p : V → Bool) :=
  acc (switchCube s) (fun u => mark (across E p u))

theorem times (A B : Prop) : mark (A ∧ B) = mark A * mark B := by
  by_cases a : A <;> simp [mark,a]

theorem two (nd : s.Nodup) (E : List (Edge V)) (p : V → Bool) :
    SignedSum.count s E p = completions s E p * crossCount s E p := by
  have h : SignedSum.count s E p = acc (switchCube s) (fun q => acc (switchCube s) fun r =>
      mark (proper E p r) * mark (across E p (shift r q))) := by
    apply SignedSum.change
    intro q m
    have k : coupling p q ∈ switchCube s :=
      member.mpr (fun x u => by simp [coupling,cube_off m u])
    rw [← translate nd k]
    simp only [split,times]
  rw [h,exchange]
  have u : ∀ r ∈ switchCube s, acc (switchCube s) (fun q =>
      mark (proper E p r) * mark (across E p (shift r q))) =
      crossCount s E p * mark (proper E p r) := by
    intro r m
    rw [factor,translate nd m (fun q => mark (across E p q)),Int.mul_comm]
    rfl
  rw [SignedSum.change u,factor,Int.mul_comm]
  rfl

end Xinghan.Joint.IndependentFields
