import ThirteenCoreShut

/-! 面上的无符号净次数沿每条公共边相等。任何偏离一个单位的出现都会形成可整批删去的集合。 -/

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

variable {t : Face V}

def exceptional (fs : List (Face V)) (t : Face V) :=
  (charge fs t.1 t.2.1 t.2.2).natAbs ≠ 1

theorem swings.unit (r : swings t a x y) :
    exceptional fs t ↔ (charge fs a x y).natAbs ≠ 1 := by
  unfold exceptional
  rcases r with rfl|rfl|rfl
  · rfl
  · change (charge fs x y a).natAbs ≠ 1 ↔ _
    rw [charge.rotate fs a x y]
  change (charge fs y a x).natAbs ≠ 1 ↔ _
  rw [charge.turn fs a x y]

theorem swings.size_eq (r : swings t a x y ∨ swings t a y x) :
    exceptional fs t ↔ (charge fs a x y).natAbs ≠ 1 := by
  rcases r with k|k
  · exact k.unit
  rw [k.unit,charge.neg fs a x y,Int.natAbs_neg]

theorem good_border (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (p : corner (cut G v) fs x y a) (m : (charge fs a x y).natAbs ≠ 1) :
    flow (border Y) x y = 0 := by
  apply Classical.byContradiction
  intro k
  rcases net_mem k with e|e
  · exact m (by rw [rim_value w q e p]; rfl)
  have h := rim_value w q e p.flip
  rw [charge.neg fs a x y] at h
  omega

theorem exceptional_shut (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs) :
    shut fs Y (exceptional fs) := by
  intro t m d x y e
  obtain ⟨xy,a,p,h⟩ := e.at_corner m q.1
  have u := (swings.size_eq h).mp d
  refine ⟨good_border w q p u,?_⟩
  intro r n g
  obtain ⟨_,b,f,k⟩ := g.at_corner n q.1
  apply (swings.size_eq k).mpr
  by_cases eq : a = b
  · exact eq ▸ u
  rw [interior_pair w q xy p f eq,Int.natAbs_neg] at u
  exact u

theorem cyclic_unit (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (c₀ : CyclicFace fs a x y) : (charge fs a x y).natAbs = 1 := by
  have f := shut.empty q (rim_clean w) (exceptional_shut w q)
  rcases c₀ with p|p|p
  · exact not_not.mp (f _ p)
  · rw [charge.rotate fs a x y]
    exact not_not.mp (f _ p)
  rw [charge.turn fs a x y]
  exact not_not.mp (f _ p)
end Xinghan.Joint.Core
