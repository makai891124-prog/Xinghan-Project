import ThirteenTableCoreTime

/-! 表外路径即使在下一次换色时重新合并，任意多轮五步回返和拼接的十时刻记录仍逐点相同。 -/

namespace Xinghan.Joint.TableCore

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support Linkage Visible Hexagon Split SmallControl BoundaryCore LiftWalk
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


open Xinghan.Kempe (Color flip flip_flip Link Two)
open Xinghan.Boundary (Proper Colorable)
variable {c c₀ c₁ : V → Color} {f : Shadow.Ink → Color} {a₀ b₀ : Color}

noncomputable def again (G : Graph V) (v : V) (Y : Seat → V) (f : Shadow.Ink → Color)
    (s : List V) (c : V → Color) : Nat → V → Color
  | 0 => c
  | n+1 => Fixed.back5 G v Y f (again G v Y f s c n) s

theorem matchOn.rounds (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (sup : Supports (cut G v) s) (sub : Supports (cut (reduced G v fs) v) l)
    (h : matchOn fs c c₀) (f : Shadow.Ink → Color) (n : Nat) :
    matchOn fs (again G v Y f s c n) (again (reduced G v fs) v Y f l c₀ n) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact matchOn.half w q sup sub ih f

noncomputable def tenAt (G : Graph V) (v : V) (Y : Seat → V) (f : Shadow.Ink → Color)
    (s : List V) (c : V → Color) (n : Nat) :=
  Ten.tape G v Y f (again G v Y f s c n) (again G v Y f s c (n+1))

theorem matchOn.ten (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (sup : Supports (cut G v) s) (sub : Supports (cut (reduced G v fs) v) l)
    (h : matchOn fs c c₀) (f : Shadow.Ink → Color) (n : Nat) (m : Seen fs a) :
    tenAt G v Y f s c n a = tenAt (reduced G v fs) v Y f l c₀ n a := by
  unfold tenAt Ten.tape
  have r (k : Nat) :
      (fun i => Fixed.runRole G v Y f (again G v Y f s c k) i a) =
      (fun i => Fixed.runRole (reduced G v fs) v Y f (again (reduced G v fs) v Y f l c₀ k) i a) :=
    funext fun i => matchOn.role w q (matchOn.rounds w q sup sub h f k) f i m
  rw [r,r]

end Xinghan.Joint.TableCore
