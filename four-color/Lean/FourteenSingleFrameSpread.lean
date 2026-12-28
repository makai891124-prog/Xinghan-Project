import FourteenPrescribeResult

/-! 一条有向边上的判断，只要在三角面内轮换不变、跨内边不变，就能传到整张面表。 -/

namespace Xinghan.Joint.SingleFrame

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
open Xinghan.Joint.StripFlow (sheet)
open Xinghan.Joint.OddFlow (insideList)
open Xinghan.Joint.BinaryRows (row row_at)
open Xinghan.Joint.Relative (one)
open Xinghan.Joint.Repaint (first second)
open Xinghan.Joint.OneSeat (single)
variable {g : V → Color} {μ h : V → Bool} {p : V → Int}
  {α β γ δ : Int} {i₁ i₂ : Seat}
open Xinghan.Joint.SquareStep (small double narrow feeds)
variable {A B : V → V → Prop} {F : (V → V → Prop) → Prop}
  {b₁ b₂ : (V → V → Prop) → Int}
open Xinghan.Joint.UnitCuts
variable {Q : Face V → Int} {f : Face V} {P : V → V → Int}
open Xinghan.Joint.FaceCuts
open Xinghan.Joint.PortField (inlet admissible)
variable {i₃ i₄ o : Seat}
open Xinghan.Joint.PortPairs
open Xinghan.Joint.SquareStep (label centered)
open Xinghan.Joint.Completion (tones)
open Xinghan.Joint.Directed (path)
open Xinghan.Joint.CommonEdge (compatible cutSide)
open Xinghan.Joint.FaceSwitch (inner off fee over possible change)
open Xinghan.Joint.RouteCost (accepts trip atLeast)
variable {p₁ : V → Int}
open Xinghan.Joint.FaceSwitch (avoids)
open Xinghan.Joint.GrowRegion (bypass)
open Xinghan.Joint.FaceSwitch (adjust)
variable {P₁ : V → V → Int}
open Xinghan.Joint.BinaryRows (works)
variable {L : (V → V → Int) → Int} {T : V → V → Int}
open Xinghan.Joint.Forms (probe vanishes constantOn dot)
open Xinghan.Joint.FaceParity (countAt thin mixed)
open Xinghan.Joint.ChangeField (routes)
open Xinghan.Joint.OddFlow (payment)
open Xinghan.Joint.ParityMarks (reads)
variable {ν : V → Bool}
open Xinghan.Joint.Prescribe (fits realized)

def crosses (D : List (Edge V)) (A : V → V → Prop) :=
  ∀ x y, (x,y) ∈ D → (A x y ↔ A y x)

def anywhere (fs : List (Face V)) (A : V → V → Prop) (x y : V) :=
  ((x,y) ∈ fs.flatMap sides → A x y) ∧ ((y,x) ∈ fs.flatMap sides → A y x)

theorem adjacent (m : sheet G v Y fs) (d : insideList Y fs D)
    (r : crosses D A) (i : (x,y) ∈ fs.flatMap sides) : anywhere fs A x y ↔ A x y := by
  refine ⟨fun h => h.1 i,fun h => ⟨fun _ => h,fun j => ?_⟩⟩
  have k := d.mem_iff.mp i
  rw [List.mem_append,List.mem_append] at k
  rcases k with (k|k)|k
  · have t := d.mem_iff.mp j
    have u := excludes m d k
    have f := Surgery.rim_clean m.wheel _ _ k
    simp only [List.mem_append,List.mem_map] at t
    rcases t with (l|l)|⟨⟨a,b⟩,l,e⟩
    · exact False.elim (f l)
    · exact False.elim (u.2 l)
    cases e
    exact False.elim (u.1 l)
  · exact (r _ _ k).mp h
  obtain ⟨⟨a,b⟩,l,e⟩ := List.mem_map.mp k
  cases e
  exact (r _ _ l).mpr h

theorem passes (m : sheet G v Y fs) (d : insideList Y fs D) (r : crosses D A)
    (s : region fs A) :
    Crease.spreads fs (fun x y _ => anywhere fs A x y) := by
  refine ⟨fun _ _ _ _ t => And.symm t,?_,fun _ _ _ _ _ _ t => t⟩
  intro x y z f t
  rcases f with h|h
  · exact (adjacent m d r (CutPath.mem (rotate h))).mpr ((s _ _ _ h).mp (t.1 (CutPath.mem h)))
  have k := (s _ _ _ (rotate (rotate h))).mpr (t.2 (CutPath.mem h))
  exact And.symm ((adjacent m d r (CutPath.mem (rotate (rotate h)))).mpr k)

theorem spread (m : Completion.scene G s v Y fs) (d : insideList Y fs D)
    (r : crosses D A) (p : region fs A) (i : (x,y) ∈ fs.flatMap sides)
    (u : A x y) (j : (a,b) ∈ fs.flatMap sides) : A a b := by
  obtain ⟨z,h⟩ := side_hit i
  obtain ⟨w,f⟩ := side_hit j
  have k := StripFlow.underlying m
  have t := Crease.all_faces m (passes k d r p)
    (show Crease.side fs x y z from .inl h) ((adjacent k d r i).mpr u)
    (show Crease.side fs a b w from .inl f)
  exact t.1 j

end Xinghan.Joint.SingleFrame
