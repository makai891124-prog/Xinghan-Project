import FourteenEdgeScoreResult

/-! 三维整点只读两个坐标。距离平方除四余二时，任取两个坐标都能区分端点。 -/

namespace Xinghan.Joint.Lattice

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

abbrev Point := Int × Int × Int

def sq (α : Int) := α * α

def norm (p q : Point) :=
  sq (p.1-q.1) + sq (p.2.1-q.2.1) + sq (p.2.2-q.2.2)

def drop (p : Point) : Point := (p.1/2,p.2.1/2,p.2.2/2)
def read (p : Point) : Color := (parity p.1,parity p.2.1)
def spin (p : Point) : Point := (p.2.1,p.2.2,p.1)

variable {P Q : Point}

theorem bit (α : Int) : sq α % 4 = α % 2 := by
  have h := Int.emod_add_mul_ediv α 2
  have z : sq α = 4 * (sq (α / 2) + (α / 2)*(α % 2)) + sq (α % 2) := by
    unfold sq
    grind only
  have u : sq (α % 2) = α % 2 := by
    have i : α % 2 = 0 ∨ α % 2 = 1 := by omega
    rcases i with i|i <;> rw [i] <;> rfl
  rw [u] at z
  omega

theorem residue (P Q : Point) : norm P Q % 4 = (P.1-Q.1)%2 +
    (P.2.1-Q.2.1)%2 + (P.2.2-Q.2.2)%2 := by
  unfold norm
  have i := bit (P.1-Q.1)
  have j := bit (P.2.1-Q.2.1)
  have k := bit (P.2.2-Q.2.2)
  omega

theorem aligned (α β : Int) : parity α = parity β ↔ (α-β)%2 = 0 := by
  simp only [parity,decide_eq_decide]
  omega

theorem separate (e : norm P Q % 4 = 2) : read P ≠ read Q := by
  intro i
  simp only [read,Prod.mk.injEq,aligned] at i
  rw [residue] at e
  omega

theorem turn (P Q : Point) : norm (spin P) (spin Q) = norm P Q := by
  unfold norm spin
  simp only
  omega

theorem any_two (e : norm P Q % 4 = 2) :
    read P ≠ read Q ∧ read (spin P) ≠ read (spin Q) ∧
      read (spin (spin P)) ≠ read (spin (spin Q)) :=
  ⟨separate e,separate (by rw [turn,e]),separate (by rw [turn,turn,e])⟩

end Xinghan.Joint.Lattice
