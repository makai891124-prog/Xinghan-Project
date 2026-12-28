import FourteenLatticeRead

/-! 距离平方能除以四时，三个坐标可以一起下移一位，负数也取欧几里得商。 -/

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
variable {P Q : Point}

theorem reduce (h : norm P Q % 4 = 0) :
    (P.1-Q.1) = 2*((drop P).1-(drop Q).1) ∧
    (P.2.1-Q.2.1) = 2*((drop P).2.1-(drop Q).2.1) ∧
    (P.2.2-Q.2.2) = 2*((drop P).2.2-(drop Q).2.2) := by
  rw [residue] at h
  simp only [drop]
  omega

theorem quarter (h : norm P Q % 4 = 0) :
    norm P Q = 4 * norm (drop P) (drop Q) := by
  obtain ⟨i,j,k⟩ := reduce h
  unfold norm sq
  rw [i,j,k]
  grind only

def origin : Point := (0,0,0)

def push (P Q : Point) : Point :=
  (P.1+2*Q.1,P.2.1+2*Q.2.1,P.2.2+2*Q.2.2)

theorem magnify (A P Q : Point) :
    norm (push A P) (push A Q) = 4 * norm P Q := by
  simp only [norm,sq,push]
  grind only

theorem independent (A B P Q : Point) :
    norm (push A P) (push B Q) % 4 = norm A B % 4 := by
  rw [residue,residue]
  simp only [push]
  omega

def bitValue (b : Bool) : Int := if b then 1 else 0

def tetra (c : Color) : Point := (bitValue c.1,bitValue c.2,bitValue (xor c.1 c.2))

theorem val (a b : Bool) : sq (bitValue a - bitValue b) = if a = b then 0 else 1 := by
  cases a <;> cases b <;> rfl

theorem unit (h : c₁ ≠ c₂) : norm (tetra c₁) (tetra c₂) = 2 := by
  have t : xor c₁.1 c₁.2 = xor c₂.1 c₂.2 ↔ (c₁.1 = c₂.1 ↔ c₁.2 = c₂.2) :=
    ThreeMasks.equal_bits
  have k : ¬(c₁.1 = c₂.1 ∧ c₁.2 = c₂.2) := fun u => h (Prod.ext u.1 u.2)
  simp only [norm,tetra,val]
  grind only

theorem left (c : Color) : read (tetra c) = c := by
  have i (b : Bool) : parity (bitValue b) = b := by cases b <;> rfl
  exact Prod.ext (i _) (i _)

end Xinghan.Joint.Lattice
