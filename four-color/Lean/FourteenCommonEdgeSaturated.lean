import FourteenCommonEdgePanel

/-! 区域索取两个单位时，它的每条内部割边都必须取满。换任何相同面和、相同端口的内部实现也不例外。 -/

namespace Xinghan.Joint.CommonEdge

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

theorem saturated (a : bounded D W) (h : total D (send A W) = capacity D A)
    (e : (x,y) ∈ D) : send A W x y = toll A x y := by
  induction D with
  | nil => exact (List.not_mem_nil e).elim
  | cons f D ih =>
    obtain ⟨i,j⟩ := f
    have u := a i j List.mem_cons_self
    have k : bounded D W := fun _ _ t => a _ _ (List.mem_cons_of_mem _ t)
    have l := limit k A
    have r : send A W i j ≤ toll A i j := by
      unfold small at u
      unfold send sign hit toll
      grind only
    rw [total_cons,cap_cons] at h
    rcases List.mem_cons.mp e with eq|p
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      omega
    exact ih k (by omega) p

theorem field_mass (c : compatible G Y fs Q W) (A : V → V → Prop) :
    mass fs (row W) A = mass fs Q A := by
  unfold mass
  apply congrArg List.sum
  exact List.map_congr_left (fun f h => by rw [c.2.2 _ h])

theorem equality (m : sheet G v Y fs) (d : insideList Y fs D)
    (c : compatible (cut G v) Y fs Q W) (a : full fs D Q A) :
    total D (send A W) = capacity D A := by
  have t := field a.1 d c.2.1 (fun _ _ e => c.1.rev _ _ (OddFlow.edgeOf m d e))
  unfold request at t
  rw [field_mass c,combined m.wheel] at t
  have n := a.2
  unfold need at n
  have k := bound Y A .r
  have l := bound Y A .t
  have r := limit (W := W) (D := D) (fun _ _ e => c.1.bound _ _ (OddFlow.edgeOf m d e)) A
  omega

def cutSide (D : List (Edge V)) (A : V → V → Prop) (x y : V) :=
  ((x,y) ∈ D ∨ (y,x) ∈ D) ∧ A x y ∧ ¬A y x

theorem forced (m : sheet G v Y fs) (d : insideList Y fs D) (a : full fs D Q A)
    (e : cutSide D A x y) (c : compatible (cut G v) Y fs Q W) : W x y = 1 := by
  have h {i j : V} := saturated (x := i) (y := j) (A := A) (W := W) (D := D)
    (fun _ _ t => c.1.bound _ _ (OddFlow.edgeOf m d t)) (equality m d c a)
  obtain ⟨k,l,r⟩ := e
  rcases k with p|p
  · have u := h p
    simpa [send,sign,hit,toll,l,r] using u
  have u := h p
  have v := c.1.rev _ _ (OddFlow.edgeOf m d p)
  simp [send,sign,hit,toll,l,r] at u
  omega

end Xinghan.Joint.CommonEdge
