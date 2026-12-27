import ThirteenCorePositive

/-! 任一有向边只可能给一个第三点。若边不在五圈，反向也恰有一个第三点。 -/

namespace Xinghan.Joint.Core

open Xinghan.Joint.Stream Pulse Shore Surgery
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

def outer (Y : Seat → V) (x y : V) := (x,y) ∈ border Y ∨ (y,x) ∈ border Y

theorem one_third (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (p : CyclicFace fs a x y) (r : CyclicFace fs b x y) : a = b := by
  apply Classical.byContradiction
  intro n
  have := interior_pair w q (read_cyclic q.1 p).2.1
    (corner.of_face q.1 p) (corner.of_face q.1 r) n
  rw [positive_face w q p,positive_face w q r] at this
  omega

theorem opposite_third (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (p : CyclicFace fs a x y) (m : ¬outer Y x y) :
    ∃ b, b ≠ a ∧ CyclicFace fs b y x := by
  apply Classical.byContradiction
  intro n
  have k : limited fs a v x y := by
    rintro i (t|t)
    · exact .inl (one_third w q t p)
    exact .inl (Classical.byContradiction fun h => n ⟨i,h,t⟩)
  have e := (read_cyclic q.1 p).1.2.1
  have l := balance_pair q.1 k e
  rw [hub_zero q.1,positive_face w q p] at l
  exact m (net_mem (by omega))

theorem second_seen (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (p : CyclicFace fs a x y) (m : corner (cut G v) fs x y b) (ab : a ≠ b) :
    CyclicFace fs b y x := by
  have e := corner.of_face q.1 p
  have k : ¬outer Y x y := by
    rintro (n|n)
    · exact ab (single_rim w q n e m)
    exact ab (single_rim w q n e.flip m.flip)
  obtain ⟨c,ca,r⟩ := opposite_third w q p k
  have l := (two_corners w q (read_cyclic q.1 p).2.1 e m (corner.of_face q.1 r).flip ab)
    |>.resolve_left ca
  exact l ▸ r
end Xinghan.Joint.Core
