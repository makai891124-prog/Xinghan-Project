import ThirteenTableCoreRoot

/-! 每步都在当前着色上重算连通分量。沿整条递推链同时保留表内顶点的颜色和角色。 -/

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

theorem matchOn.steps (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (h : matchOn fs c c₀) (f : Shadow.Ink → Color) (n : Nat) :
    matchOn fs (Fixed.run5 G v Y f c n) (Fixed.run5 (reduced G v fs) v Y f c₀ n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [Fixed.run5,Fixed.move,Fixed.pos]
    exact matchOn.switch w q ih (see_seat w q.1 _) _ _

theorem matchOn.role (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (h : matchOn fs c c₀) (f : Shadow.Ink → Color) (n : Nat) (m : Seen fs a) :
    Fixed.runRole G v Y f c n a = Fixed.runRole (reduced G v fs) v Y f c₀ n a := by
  unfold Fixed.runRole
  rw [matchOn.steps w q h f n a m]

theorem covered (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (sup : Supports (cut G v) s) (sub : Supports (cut (reduced G v fs) v) l)
    (m : Seen fs a) : a ∈ s ∧ a ∈ l := by
  obtain ⟨b,d,t⟩ := m
  have g := (all_edges w q).mp (cyclic_edge t)
  exact ⟨(sup.2 _ _ g.1).1,(sub.2 _ _ (reduced_edge.mpr g)).1⟩

theorem matchOn.half (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (sup : Supports (cut G v) s) (sub : Supports (cut (reduced G v fs) v) l)
    (h : matchOn fs c c₀) (f : Shadow.Ink → Color) :
    matchOn fs (Fixed.back5 G v Y f c s) (Fixed.back5 (reduced G v fs) v Y f c₀ l) := by
  intro i m
  obtain ⟨u,t⟩ := covered w q sup sub m
  rw [Fixed.back5,Fixed.back5,ite_eq_left u,ite_eq_left t,matchOn.role w q h _ _ m]

end Xinghan.Joint.TableCore
