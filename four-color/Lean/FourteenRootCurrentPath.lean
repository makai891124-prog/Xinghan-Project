import FourteenRootCurrentRegions

/-! 每一步都经过两张颜色合计各异的三角面。按面表读，左边的第三点在 BD 根，反向的第三点在 AC 根。 -/

namespace Xinghan.Joint.RootCurrent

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
open Xinghan.Joint.Area (reversed negative)
open Xinghan.Joint.Directed (path)
variable {L M N : V → Prop} {p q : V → Int}
open Xinghan.Joint.StripFlow
open Xinghan.Joint.RootAxis
open Xinghan.Joint.Completion (tones)
open Xinghan.Kempe (Link Two)
variable {g : V → Color}

def narrow (G : Graph V) (v : V) (Y : Seat → V) (fs : List (Face V)) (g : V → Color)
    (x y : V) :=
  (cut G v).edge x y ∧ ¬ Core.outer Y x y ∧ RootStrip.bridge G v Y g x y ∧
  ∃ z w, CyclicFace fs x y z ∧ CyclicFace fs y x w ∧ bd G v Y g z ∧ ac G v Y g w ∧
    Kempe.Distinct g x y z w

theorem inside (m : sheet G v Y fs) (b : banks fs L M)
    (u : arc fs L M x y) : ¬ Core.outer Y x y := by
  obtain ⟨_,⟨z,f,k⟩,⟨w,h,l⟩⟩ := u
  have n : z ≠ w := by intro e; exact b.apart _ l (e ▸ k)
  have p := Core.corner.of_face m.shortest.1 (rotate (rotate f))
  have q := Core.corner.of_face m.shortest.1 (rotate (rotate h))
  rintro (a|a)
  · exact n (Core.single_rim m.wheel m.shortest a p q.flip)
  exact n (Core.single_rim m.wheel m.shortest a p.flip q)

theorem convert (m : sheet G v Y fs) (a : Panel G v Y l tones g)
    (u : arc fs (ac G v Y g) (bd G v Y g) x y) :
    narrow G v Y fs g x y := by
  refine ⟨StripFlow.internal m u,inside m (regions m g) u,u.1,?_⟩
  obtain ⟨_,⟨z,f,k⟩,⟨w,h,d⟩⟩ := u
  obtain ⟨e,i,j⟩ := tri_edges m.shortest.1.1 f
  obtain ⟨_,r,t⟩ := tri_edges m.shortest.1.1 h
  have pr := a.proper
  exact ⟨z,w,f,h,k,d,⟨pr _ _ e,(pr _ _ j).symm,pr _ _ r,pr _ _ i,(pr _ _ t).symm,(separate d k).symm⟩⟩

theorem follows {F H : V → V → Prop} (h : ∀ i j, F i j → H i j) (t : path F x y) : path H x y := by
  induction t with
  | start => exact .start
  | step _ e ih => exact .step ih (h _ _ e)

theorem forced (m : sheet G v Y fs) (a : Panel G v Y l tones g)
    (h : bd G v Y g (Y .t)) :
    path (narrow G v Y fs g)
      (startAt fs (ac G v Y g) (bd G v Y g) Y)
      (endAt fs (ac G v Y g) (bd G v Y g) Y) := by
  exact follows (fun _ _ => convert m a) (through m (regions m g) (linked a h))

end Xinghan.Joint.RootCurrent
