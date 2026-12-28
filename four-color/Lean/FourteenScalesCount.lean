import FourteenScalesWrite

/-! 用四进制把 n 份两位读数与 0 到四的 n 次方减一逐一对应。 -/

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

def digit (c : Color) : Fin 4 :=
  if c.1 then (if c.2 then 3 else 1) else (if c.2 then 2 else 0)

def pair (a : Fin 4) := SquareStep.read a.val

theorem unpack (c : Color) : pair (digit c) = c := by
  obtain ⟨x,y⟩ := c
  cases x <;> cases y <;> rfl

theorem pair_inj : Function.Injective pair := by
  intro a b h
  apply Fin.ext
  have := SquareStep.same_read.mp h
  omega

theorem pack (a : Fin 4) : digit (pair a) = a :=
  pair_inj (unpack _)

def pushDigit (a : Fin 4) (b : Fin (4^n)) : Fin (4^(n+1)) :=
  ⟨a.val+4*b.val,by rw [Nat.pow_succ]; omega⟩

def firstDigit (a : Fin (4^(n+1))) : Fin 4 := ⟨a.val%4,by omega⟩

def remaining (a : Fin (4^(n+1))) : Fin (4^n) :=
  ⟨a.val/4,(Nat.div_lt_iff_lt_mul (by omega)).mpr (Nat.lt_of_lt_of_eq a.isLt (Nat.pow_succ 4 n))⟩

theorem split (a : Fin 4) (b : Fin (4^n)) :
    firstDigit (pushDigit a b) = a ∧ remaining (pushDigit a b) = b := by
  constructor <;> apply Fin.ext <;> simp only [firstDigit,remaining,pushDigit] <;> omega

theorem join (a : Fin (4^(n+1))) :
    pushDigit (firstDigit a) (remaining a) = a := by
  apply Fin.ext
  exact Nat.mod_add_div a.val 4

def numberOf : (n : Nat) → (Fin n → Color) → Fin (4^n)
  | 0,_ => ⟨0,by simp⟩
  | n+1,x => pushDigit (digit (x 0)) (numberOf n (fun i => x i.succ))

def nameOf : (n : Nat) → Fin (4^n) → Fin n → Color
  | 0,_ => Fin.elim0
  | n+1,a => Fin.cases (motive:=fun _ => Color) (pair (firstDigit a)) (nameOf n (remaining a))

theorem back (n : Nat) (x : Fin n → Color) : nameOf n (numberOf n x) = x := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    rw [numberOf,nameOf,(split _ _).1,(split _ _).2,unpack,ih]
    funext i
    cases i using Fin.cases <;> rfl

theorem back_number (n : Nat) (a : Fin (4^n)) : numberOf n (nameOf n a) = a := by
  induction n with
  | zero => apply Fin.ext; simp [numberOf]
  | succ n ih =>
    simp only [numberOf,nameOf,Fin.cases_zero,Fin.cases_succ,pack,ih,join]

end Xinghan.Joint.Scales
