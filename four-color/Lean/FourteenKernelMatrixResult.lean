import FourteenKernelMatrixRows

/-! 从任意方向书写的一张简单边表恢复核的实际基数。逐行取模已经足够。 -/

namespace Xinghan.Joint.KernelMatrix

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
open Xinghan.Fixed (switchCube raiseBit cube_off cube_matches)
open Xinghan.SignCube (sum_add sum_swap sum_scale sum_zero)

variable {X Y' : Type} {xs : List X} {f g : X → Int} {p q t : V → Bool}

open SignedSum

open AdjacencySum (simple link)
variable {r : V → Bool} {f₀ g₀ : V → Int}


def null (s : List V) (W : V → V → Int) (p : V → Bool) :=
  ∀ x ∈ s, acc s (fun y => W x y * one (p y)) % 2 = 0

noncomputable def cardinal (s : List V) (W : V → V → Int) :=
  acc (switchCube s) (fun p => mark (null s W p))

theorem criterion (nd : s.Nodup) (a : inside s D) (d : simple D) (p : V → Bool) :
    kernel D p ↔ null s (A D) p := by
  have h (x : V) : acc s (fun y => A D x y * one (p y)) = row D (opposite p) x :=
    expand nd a d (fun y => one (p y)) x
  simp only [null,h]
  refine ⟨fun k x _ => k x,fun k x => ?_⟩
  by_cases u : x ∈ s
  · exact k x u
  · rw [outside a u]; rfl

theorem ones_null (nd : s.Nodup) (a : inside s D) (d : simple D) :
    closed D ↔ null s (A D) (fun _ => true) := by
  rw [← criterion nd a d]
  rfl

theorem key (nd : s.Nodup) (a : inside s D) (d : simple D) :
    size s D = cardinal s (A D) := by
  simp only [size,cardinal,criterion nd a d]

noncomputable def polynomial (s : List V) (E : List (Edge V)) :=
  acc (parts E) (fun D =>
    (-1 : Int) ^ D.length * mark (null s (A D) (fun _ => true)) * cardinal s (A D))

theorem identify (nd : s.Nodup) (a : inside s E) (d : simple E) : Z s E = polynomial s E := by
  apply SignedSum.change
  intro D m
  have l := SignedSum.selected.mp m
  have u : inside s D := fun x y h => a x y (l.subset h)
  have v := AdjacencySum.sub d l
  rw [key nd u v,ones_null nd u v]

theorem triangle (w : Completion.scene G s v Y fs) (j : AdjacencySum.presents G E)
    (d : simple E) :
    4 ^ s.length * polynomial s E = 2 ^ (E.length + 1) * TriangleMass.number s E := by
  rw [← identify w.supp.1 (AdjacencySum.contains w.supp j) d]
  exact TriangleMass.scene w j

end Xinghan.Joint.KernelMatrix
