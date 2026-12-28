import FourteenSignFieldRecord

/-! 外圈读数为零，当且仅当左右两邻复用同色。两处相邻零就是补点出口。 -/

namespace Xinghan.Joint.SignField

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
variable {o : Seat}

noncomputable def rim (Y : Seat → V) (fs : List (Face V)) (σ : V → V → V → Int) :=
  fun o => charge fs σ (Y o)

def gates (Q : Seat → Int) := ∃ o, Q o = 0 ∧ Q (next o) = 0

theorem next_back (o : Seat) : next (back o) = o := Shadow.cycle o
theorem back_next (o : Seat) : back (next o) = o := Shadow.cycle o

theorem outside (m : Completion.scene G s v Y fs) (r : reads fs (observed g) σ) (o : Seat) :
    rim Y fs σ o = (direction (g (Y o)) (g (Y (back o))) -
      direction (g (Y o)) (g (Y (next o)))) % 3 := by
  unfold rim
  rw [measured r,outside_sum m.shortest.1 m.wheel]
  rfl

theorem zero (m : Completion.scene G s v Y fs) (h : Proper (cut G v).edge g)
    (r : reads fs (observed g) σ) (o : Seat) :
    rim Y fs σ o = 0 ↔ g (Y (back o)) = g (Y (next o)) := by
  rw [outside m r]
  have e := m.wheel.edge (back o)
  rw [next_back] at e
  constructor
  · intro k
    apply dir_injective (h _ _ e).symm (h _ _ (m.wheel.edge o))
    have u := dir_range (g (Y o)) (g (Y (back o)))
    have a := dir_range (g (Y o)) (g (Y (next o)))
    omega
  intro eq
  rw [eq,Int.sub_self]
  rfl

theorem restore (m : Completion.scene G s v Y fs) (f : balanced Y fs σ)
    (d : gates (rim Y fs σ)) : DoubleUse G v := by
  obtain ⟨g,h,r⟩ := to_color m f
  obtain ⟨o,u,t⟩ := d
  have e := (zero m h r o).mp u
  have a := (zero m h r _).mp t
  rw [back_next] at a
  have l := (m.wheel.view o).rim.1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,pos,atSeat] at l
  refine ⟨g,_,_,_,_,h,m.wheel.spoke (back o),m.wheel.spoke (next o),
    m.wheel.spoke o,m.wheel.spoke (next (next o)),?_,?_,?_,?_,e,a⟩ <;>
    (try simp only [back,atSeat]) <;> grind only

end Xinghan.Joint.SignField
