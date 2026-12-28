import FourteenScalesRead

/-! 每一层只放一个四面体的数字。层间允许任意留白，原来的三个坐标始终够用。 -/

namespace Xinghan.Joint.Scales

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

open Xinghan.Joint.Gauge (parity)
variable {α β γ δ ι κ : Int} {q r n : Nat} {c₁ c₂ : Color}
open Xinghan.Joint.Lattice (Point norm drop push read tetra origin level peel plots)
variable {P Q : Point} {D E : List Bool}

def encode : (d : List Bool) → Names d → Point
  | [], _ => origin
  | false::d, x => push origin (encode d x)
  | true::d, x => push (tetra (x (0 : Fin (width d+1)))) (encode d (fun i => x i.succ))

theorem head_value (c : Color) (P : Point) : read (push (tetra c) P) = c := by
  have u : read (push (tetra c) P) = read (tetra c) := by
    simp only [Lattice.read,Prod.mk.injEq,Lattice.aligned,push]
    omega
  rw [u,Lattice.left]

theorem low (a : Bool) (t : Int) : (Lattice.bitValue a + 2*t)/2 = t := by
  unfold Lattice.bitValue
  split <;> omega

theorem tail (c : Color) (P : Point) : drop (push (tetra c) P) = P := by
  simp only [drop,push,tetra,low]

theorem inverse (D : List Bool) (x : Names D) : decode D (encode D x) = x := by
  induction D with
  | nil => exact funext fun i => Fin.elim0 i
  | cons b D ih =>
    cases b with
    | false =>
      have q : origin = tetra (false,false) := rfl
      rw [encode,decode,q,tail]
      exact ih x
    | true =>
      rw [encode,decode,head_value,tail,ih]
      apply funext
      intro i
      change Fin (width D + 1) at i
      cases i using Fin.cases <;> rfl

theorem realize (D : List Bool) {x y : Names D} (e : x ≠ y) :
    admissible D (norm (encode D x) (encode D y)) := by
  induction D with
  | nil => exact False.elim (e (funext fun i => Fin.elim0 i))
  | cons b D ih =>
    cases b with
    | false =>
      rw [encode,encode,Lattice.magnify]
      exact next _ (ih e)
    | true =>
      rw [encode,encode]
      by_cases k : x (0 : Fin (width D+1)) = y (0 : Fin (width D+1))
      · rw [k,Lattice.magnify]
        apply next
        apply ih
        intro h
        apply e
        funext i
        change Fin (width D+1) at i
        cases i using Fin.cases with
        | zero => exact k
        | succ j => exact congrFun h j
      apply head
      rw [Lattice.independent,Lattice.unit k]
      rfl

end Xinghan.Joint.Scales
