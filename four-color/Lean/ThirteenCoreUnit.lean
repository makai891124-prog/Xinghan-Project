import ThirteenCoreSum

/-! 沿五圈读到一个净单位，内部两面净次数严格反号。 -/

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

theorem nodup_positive (m : E.Nodup) (n : oriented E) (h : (x,y) ∈ E) :
    flow E x y = 1 := by
  have nr := n x y h
  have ne : x ≠ y := fun t => nr (by subst y; exact h)
  have f := List.perm_cons_erase h
  have nd := List.nodup_cons.mp (f.nodup_iff.mp m)
  have rest : flow (E.erase (x,y)) x y = 0 := by
    apply Classical.byContradiction
    intro g
    exact (net_mem g).elim nd.1 (fun r => nr (List.mem_of_mem_erase r))
  unfold flow at *
  rw [perm_total f,total_cons,rest]
  simp [unitEdge,unitOf,ne]

theorem rim_once (w : Fixed.Wheel G v Y) (h : (x,y) ∈ border Y) :
    flow (border Y) x y = 1 := by
  apply nodup_positive _ (rim_clean w) h
  have := w.rim.1
  simp only [border,List.nodup_cons,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,List.nodup_nil] at *
  grind only

theorem hub_zero (q : Surface (cut G v).edge Y fs) : charge fs v x y = 0 := by
  apply Classical.byContradiction
  intro m
  have g := registered.at_corner (charge.has m) q
  exact g.1.2.2 rfl

theorem rim_value (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (m : (x,y) ∈ border Y) (p : corner (cut G v) fs x y a) : charge fs a x y = 1 := by
  have k : limited fs a v x y :=
    fun _ h => .inl (single_rim w q m (h.at_corner q.1) p)
  have t := balance_pair q.1 k p.1.2.2
  rw [hub_zero q.1,Int.add_zero,rim_once w m] at t
  exact t

theorem interior_pair (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (xy : (cut G v).edge x y) (p : corner (cut G v) fs x y a)
    (r : corner (cut G v) fs x y b) (ab : a ≠ b) :
    charge fs a x y = -charge fs b x y := by
  have k : limited fs a b x y :=
    fun _ h => two_corners w q xy p r (h.at_corner q.1) ab
  have z : flow (border Y) x y = 0 := by
    apply Classical.byContradiction
    intro g
    exact (net_mem g).elim (fun t => ab (single_rim w q t p r))
      (fun t => ab (single_rim w q t p.flip r.flip))
  have := balance_pair q.1 k ab
  omega
end Xinghan.Joint.Core
