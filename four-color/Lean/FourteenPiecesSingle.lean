import FourteenPiecesStart

/-! 单份记录没有出口就只有基本单零次序。无须假定同表的其他记录也失败。 -/

namespace Xinghan.Joint.Pieces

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
open Xinghan.Joint.RimSignal
variable {r t : Int}
open Xinghan.Joint.Winding
open Xinghan.Joint.TripleField
open Xinghan.Joint.Clusters (part)
variable {A B C : V → V → V → Prop} {θ : V → V → V → Int}

theorem single_run (m : Completion.scene G s v Y fs) (a : balanced Y fs σ)
    (n : ¬gates (rim Y fs σ)) : narrow (rim Y fs σ) := by
  obtain ⟨g,h,r⟩ := to_color m a
  obtain ⟨o,e⟩ := Fixed.has_merge m.wheel h
  have u : g (Y o) = g (Y (next (next o))) := e
  have z := (zero m h r (next o)).mpr (by rw [back_next]; exact u)
  have ab := h _ _ (m.wheel.edge o)
  have ac : g (Y o) ≠ g (Y (next (next (next o)))) :=
    fun j => h _ _ (m.wheel.edge (next (next o))) (u.symm.trans j)
  have ad := h _ _ (m.wheel.edge (back o))
  rw [next_back] at ad
  have bc : g (Y (next o)) ≠ g (Y (next (next (next o)))) :=
    fun j => n ⟨_,z,(zero m h r _).mpr (by rw [back_next]; exact j)⟩
  have bd : g (Y (next o)) ≠ g (Y (back o)) := fun j => n ⟨_,(zero m h r o).mpr j.symm,z⟩
  have cd : g (Y (next (next (next o)))) ≠ g (Y (back o)) :=
    h _ _ (m.wheel.edge (next (next (next o))))
  obtain ⟨k,i,t,w,b,d⟩ := reroute ab ac ad.symm bc bd cd
  refine ⟨next o,k,i,z,?_,?_,?_,?_⟩
  · rw [outside m r,back_next,← u]
    exact t
  · rw [outside m r,back_next,← u,dir_symm _ (g (Y o))]
    exact w
  · rw [outside m r,back_next,Shadow.cycle,dir_symm,
      dir_symm (g (Y (next (next (next (next o)))))) (g (Y o))]
    exact b
  rw [Shadow.cycle,outside m r]
  exact d

theorem plus_pair (t : values (rim Y fs σ) o 2 2 2 0 0) (u : values (rim Y fs τ) o 1 0 2 1 2) :
    narrow (rim Y fs (join σ τ)) ∧ narrow (rim Y fs (join σ (inverse τ))) := by
  obtain ⟨i,j,k,l,p⟩ := t
  obtain ⟨q,r,s,t,u⟩ := u
  unfold rim at *
  refine ⟨⟨o,-1,.inr rfl,?_,?_,?_,?_,?_⟩,⟨next (next o),-1,.inr rfl,?_,?_,?_,?_,?_⟩⟩ <;>
    simp only [joined,neg_charge,Shadow.cycle,i,j,k,l,p,q,r,s,t,u] <;> rfl

end Xinghan.Joint.Pieces
