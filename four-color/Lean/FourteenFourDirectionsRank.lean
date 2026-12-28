import FourteenFourDirectionsDet

/-! 四个坐标同时可检验。奇体积给出四个方向在模二下线性无关，也给出普通整数线性无关。 -/

namespace Xinghan.Joint.FourDirections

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
open OuterKernel (trace)
open TwinNumbers (beside beyond)
open StripFlow (sheet)
open SquareTurn (readOne)
variable {α : Type} {F : α → Int} {p q r t t' : V → Bool} {f g : Face V}

open Exterior (Point Six delta minors pf volume rim tile tiles pairs)

variable {J : V → Point} {X Z : Six} {P Q R : Point}

variable {T M' N' : Point}

def independent (P Q R T : Point) := ∀ (i j k l : Int) (U : Point),
  stack i j k l P Q R T = scale 2 U →
  i % 2 = 0 ∧ j % 2 = 0 ∧ k % 2 = 0 ∧ l % 2 = 0

theorem first_even {i j k l : Int} {U : Point} (a : det P Q R T % 2 = 1)
    (h : stack i j k l P Q R T = scale 2 U) : i % 2 = 0 := by
  have f := first i j k l P Q R T
  rw [h,times] at f
  have g : (i * det P Q R T) % 2 = 0 := by omega
  rw [Int.mul_emod,a,Int.mul_one,Int.emod_emod] at g
  exact g

theorem both {i j k l : Int} {U : Point} (a : det P Q R T % 2 = 1)
    (h : stack i j k l P Q R T = scale 2 U) : i % 2 = 0 ∧ j % 2 = 0 := by
  refine ⟨first_even a h,?_⟩
  rw [left] at h
  exact first_even (by rw [flip]; omega) h

theorem full (a : det P Q R T % 2 = 1) : independent P Q R T := by
  intro i j k l u h
  obtain ⟨c,d⟩ := both a h
  rw [sides] at h
  exact ⟨c,d,both (by rw [swap]; exact a) h⟩

theorem first_zero {i j k l : Int} (a : det P Q R T ≠ 0)
    (h : stack i j k l P Q R T = scale 0 P) : i = 0 := by
  have g := first i j k l P Q R T
  rw [h,times,Int.zero_mul] at g
  exact (Int.mul_eq_zero.mp g.symm).resolve_right a

theorem zero (P Q : Point) : scale 0 P = scale 0 Q := by simp [scale]

theorem pair_zero {i j k l : Int} (a : det P Q R T ≠ 0)
    (h : stack i j k l P Q R T = scale 0 P) : i = 0 ∧ j = 0 := by
  refine ⟨first_zero a h,?_⟩
  rw [left,zero P Q] at h
  exact first_zero (by rw [flip]; omega) h

theorem full_int {i j k l : Int} (a : det P Q R T ≠ 0)
    (h : stack i j k l P Q R T = scale 0 P) :
    i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 := by
  obtain ⟨c,d⟩ := pair_zero a h
  rw [sides,zero P R] at h
  exact ⟨c,d,pair_zero (by rw [swap]; exact a) h⟩

end Xinghan.Joint.FourDirections
