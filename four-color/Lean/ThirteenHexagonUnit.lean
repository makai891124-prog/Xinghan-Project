import ThirteenHexagonSource

/-! 若两个正向单位从同一点出发，至少需要两个不同的反向单位。 -/

namespace Xinghan.Joint.Hexagon

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support Linkage Visible
open Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K J M N : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {E D : List (V × V)} {T U : V → V → Int} {F L R : Bool → V → Prop} {i : Bool}

open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
variable {Y : Seat → V} {fs : List (Face V)}


variable {r : V} {R : V → V → Int}

def unitFlow (E : List (Edge V)) := ∀ x y, 0 < flow E x y → flow E x y = 1

theorem removed (e : flow E x z ≠ 0) (n : y ≠ z) :
    flow (except E x y) x z = flow E x z := by
  have zx := (incident e).symm
  have p := drop_pair (unit_skew x z) E x y
  have d : unitEdge x z x y = 0 := by simp [unitEdge,unitOf,n,zx.symm]
  rw [d,Int.mul_zero,Int.add_zero] at p
  exact p.symm

theorem second_in (v : balanced E) (q : unitFlow E)
    (m : 0 < flow E x y) (n : 0 < flow E x z) (r : y ≠ z)
    (g : flow E x a < 0) : ∃ w, w ≠ a ∧ flow E x w < 0 := by
  have ya : y ≠ a := by rintro rfl; omega
  have za : z ≠ a := by rintro rfl; omega
  let X := except E x y
  let Y := except X x z
  let Z := except Y x a
  have ez : flow X x z = flow E x z := removed (Int.ne_of_gt n) r
  have ea : flow Y x a = flow E x a := by
    have h : flow X x a = flow E x a := removed (Int.ne_of_lt g) ya
    exact (removed (E := X) (x := x) (z := a) (by omega) za).trans h
  have t : out Z (fun i => i = x) < 0 := by
    have b := v x
    rw [except_net E _ _ (incident (Int.ne_of_gt m))] at b
    change out X _ + _ = _ at b
    rw [except_net X _ _ (incident (Int.ne_of_gt n))] at b
    change out Y _ + _ + _ = _ at b
    rw [except_net Y _ _ (incident (Int.ne_of_lt g))] at b
    have k := flow_skew E a x
    have l := q a x (by omega)
    unfold Z
    omega
  obtain ⟨xx,w,xxe,_,h⟩ := out_negative t
  subst xx
  obtain ⟨b,p⟩ := except_support (Int.ne_of_lt h)
  have h₁ : flow Y x w < 0 := by rw [←p]; exact h
  have u := (except_support (Int.ne_of_lt h₁)).2
  have h₂ : flow X x w < 0 := by rw [←u]; exact h₁
  have j := (except_support (Int.ne_of_lt h₂)).2
  exact ⟨w,fun e => b.1 ⟨rfl,e⟩,by rw [←j]; exact h₂⟩
end Xinghan.Joint.Hexagon
