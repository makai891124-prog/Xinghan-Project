import ThirteenVisibleResult

/-! 从无源的整数边表中删掉一对正反方向，只在两个端点留下缺额。 -/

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

def balanced (E : List (Edge V)) := ∀ a, out E (fun i => i = a) = 0

theorem except_net (E : List (Edge V)) (x y : V) (n : x ≠ y) :
    out E (fun i => i = x) = out (except E x y) (fun i => i = x) + flow E x y := by
  have h := drop_pair (diff_skew (fun i => i = x)) E x y
  have d : diff (fun i => i = x) x y = 1 := by simp [diff,unitOf,n.symm]
  rw [d,Int.mul_one] at h
  exact h

theorem incident (e : flow E x y ≠ 0) : x ≠ y := by
  rintro rfl
  exact e ((flow_skew _).diag _)

theorem back_in (v : balanced E) (p : 0 < flow E x y) : ∃ z, flow E x z < 0 := by
  have t := except_net E _ _ (incident (Int.ne_of_gt p))
  rw [v x] at t
  obtain ⟨_,z,rfl,_,u⟩ := out_negative (show out (except E x y) (fun i => i = x) < 0 by omega)
  exact ⟨z,by rwa [←(except_support (Int.ne_of_lt u)).2]⟩

theorem forward (v : balanced E) (p : flow E x y < 0) : ∃ z, 0 < flow E x z := by
  have t := except_net E _ _ (incident (Int.ne_of_lt p))
  rw [v x] at t
  obtain ⟨_,z,rfl,_,u⟩ := out_positive (show 0 < out (except E x y) (fun i => i = x) by omega)
  exact ⟨z,by rwa [←(except_support (Int.ne_of_gt u)).2]⟩

theorem outgoing (v : balanced E) (p : flow E x y ≠ 0) : ∃ z, 0 < flow E x z :=
  if k : 0 < flow E x y then ⟨y,k⟩ else forward (y := y) v (by omega)

end Xinghan.Joint.Hexagon
