import FourteenNineSignsResult

/-! 最小索取区可从已有边表直接读出。两条输入圈边都已收到，余量方向不能从这里走出去。 -/

namespace Xinghan.Joint.PortReach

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
open Xinghan.Joint.CommonEdge
variable {z₁ z₂ : Edge V}

def closedAt (D : List (Edge V)) (W : V → V → Int) (A : V → V → Prop) :=
  ∀ x y, cutSide D A x y → W x y = 1

theorem caps (r : ∀ x y, (x,y) ∈ D → W y x = -W x y)
    (t : closedAt D W A) : total D (send A W) = capacity D A := by
  unfold capacity total
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨x,y⟩ e
  have l : A x y → ¬ A y x → W x y = 1 := fun i j => t _ _ ⟨.inl e,i,j⟩
  have u : A y x → ¬ A x y → W y x = 1 := fun i j => t _ _ ⟨.inr e,i,j⟩
  have k := r x y e
  simp only [send,sign,hit,toll]
  grind only

theorem base (m : sheet G v Y fs) (d : insideList Y fs D)
    (c : compatible (cut G v) Y fs Q W) : normal fs Q ∧ pays Y fs D Q .r .t := by
  have l := (PortPairs.exact m.wheel).mpr (lower m d c.1 c.2.1)
  refine ⟨⟨fun _ i => by rw [← c.2.2 _ i]; exact l.1.1 _ i,?_⟩,?_⟩
  · rw [← field_mass c]
    exact l.1.2
  intro B u
  rw [need,← field_mass c]
  exact l.2 B u

theorem characterization (m : sheet G v Y fs) (d : insideList Y fs D)
    (c : compatible (cut G v) Y fs Q W) (f : region fs A) :
    full fs D Q A ↔ holds Y A .r ∧ holds Y A .t ∧ closedAt D W A := by
  constructor
  · intro h
    have i := (base m d c).2
    exact ⟨present i _ f h.2,present (PortPairs.symm i) _ f h.2,
      fun _ _ e => CommonEdge.forced m d h e c⟩
  rintro ⟨i,j,k⟩
  have r : ∀ x y, (x,y) ∈ D → W y x = -W x y :=
    fun _ _ e => c.1.rev _ _ (OddFlow.edgeOf m d e)
  have t := field f d c.2.1 r
  unfold request at t
  rw [field_mass c,combined m.wheel,PortPairs.read,PortPairs.read,caps r k] at t
  refine ⟨f,?_⟩
  unfold need
  grind only

end Xinghan.Joint.PortReach
