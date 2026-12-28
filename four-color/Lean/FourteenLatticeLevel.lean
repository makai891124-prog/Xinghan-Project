import FourteenLatticeDrop

/-! 坐标同时下移任意次，只在第一次不能再同除的那一层读两位。 -/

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

def level (n : Nat) (d : Int) := ∃ b : Int, d = 4^n * (4*b+2)

def peel (P : Point) : Nat → Point
  | 0 => P
  | n+1 => peel (drop P) n

theorem base : level 0 α ↔ α % 4 = 2 := by
  simp only [level,Int.pow_zero,Int.one_mul]
  constructor
  · rintro ⟨b,rfl⟩
    omega
  intro k
  exact ⟨α/4,by omega⟩

theorem above (h : level n α) : level (n+1) (4*α) := by
  obtain ⟨b,rfl⟩ := h
  exact ⟨b,by rw [Int.pow_succ]; grind only⟩

theorem below (h : level (n+1) α) : α % 4 = 0 ∧ level n (α/4) := by
  obtain ⟨b,rfl⟩ := h
  rw [Int.pow_succ,show (4:Int)^n*4*(4*b+2)=4*(4^n*(4*b+2)) by grind only]
  exact ⟨by omega,_,Int.mul_ediv_cancel_left _ (by omega)⟩

theorem descend (h : level (n+1) (norm P Q)) : level n (norm (drop P) (drop Q)) := by
  obtain ⟨i,k⟩ := below h
  rwa [quarter i,Int.mul_ediv_cancel_left _ (by omega)] at k

theorem expose (h : level n (norm P Q)) : norm (peel P n) (peel Q n) % 4 = 2 := by
  induction n generalizing P Q with
  | zero => exact base.mp h
  | succ n ih => exact ih (descend h)

theorem observe (h : level n (norm P Q)) : read (peel P n) ≠ read (peel Q n) :=
  separate (expose h)

theorem peel_zero (P : Point) (n : Nat) :
    norm (peel P n) (peel P n) = 0 := by simp [norm,sq]

theorem unique (h : level n α) (k : level q α) : n = q := by
  induction n generalizing q α with
  | zero =>
    cases q with
    | zero => rfl
    | succ q => have i := base.mp h; have j := (below k).1; omega
  | succ n ih =>
    cases q with
    | zero => have i := base.mp k; have j := (below h).1; omega
    | succ q => exact congrArg Nat.succ (ih (below h).2 (below k).2)

end Xinghan.Joint.Lattice
