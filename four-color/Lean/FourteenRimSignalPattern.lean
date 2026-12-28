import FourteenSignFieldResult

/-! 删点后若没有出口，边界转向只容许一个零点及一种相对正负次序。 -/

namespace Xinghan.Joint.RimSignal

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

open Xinghan.Joint.Gauge
open Xinghan.Joint.Eliminate (validFaces)
variable {p q : V → Int}

open Xinghan.Joint.FanField
variable {σ τ ρ : V → V → V → Int} {g : V → Color}
open Xinghan.Shadow (next atSeat)
open Xinghan.Fixed (pos)
open Xinghan.Joint.SignField
variable {o : Seat} {Q R S T : Seat → Int} {m n h : Int}

def signed (k : Int) := k = 1 ∨ k = -1

structure wave (Q : Seat → Int) (o : Seat) (k : Int) : Prop where
  unit : signed k
  zero : Q o = 0
  one : Q (next o) = k % 3
  two : Q (next (next o)) = (-k) % 3
  three : Q (next (next (next o))) = (-k) % 3
  four : Q (next (next (next (next o)))) = k % 3

def narrow (Q : Seat → Int) := ∃ o k, wave Q o k

theorem all_directions {a b c : Color} (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) :
    direction a b ≠ direction a c ∧ direction a b ≠ direction b c ∧
      direction a c ≠ direction b c := by
  refine ⟨fun h => bc (dir_injective ab ca.symm h),?_,?_⟩
  · rw [dir_symm a b]
    exact fun h => ca (dir_injective ab.symm bc h).symm
  rw [dir_symm a c,dir_symm b c]
  exact fun h => ab (dir_injective ca bc.symm h)

theorem reroute {a b c d : Color} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    ∃ k, signed k ∧
      (direction a b - direction a c) % 3 = k % 3 ∧
      (direction a c - direction c d) % 3 = (-k) % 3 ∧
      (direction c d - direction a d) % 3 = (-k) % 3 ∧
      (direction a d - direction a b) % 3 = k % 3 := by
  have x : direction a b ≠ direction a c := fun h => bc (dir_injective ab ac h)
  have y : direction a b ≠ direction a d := fun h => bd (dir_injective ab ad h)
  obtain ⟨u,w,z⟩ := all_directions ac cd ad.symm
  have r := dir_range a b
  have s := dir_range a c
  have t := dir_range a d
  have f := dir_range c d
  have eq : direction a b = direction c d := by omega
  rw [← eq]
  by_cases h : (direction a b - direction a c) % 3 = 1
  · exact ⟨1,Or.inl rfl,by omega⟩
  exact ⟨-1,Or.inr rfl,by omega⟩

end Xinghan.Joint.RimSignal
