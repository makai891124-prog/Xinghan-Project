import FourteenTopCutTwo

/-! 给区域加上一张外侧邻面。两处割同时写满时，这张面的净和至多一。 -/

namespace Xinghan.Joint.TopCut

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
open Xinghan.Joint.FaceParity (diff)
open Xinghan.Joint.SquareStep (pairOnly)
open Xinghan.Joint.Slots (choice includes completion lone compatibleWith)
variable {R : V → V → Int} {θ : Int}

def outside (A : V → V → Prop) (f : Face V) :=
  ∀ x y, (x,y) ∈ sides f → ¬A x y

def touches (D : List (Edge V)) (A : V → V → Prop) (f : Face V) :=
  ∃ x y, (x,y) ∈ sides f ∧ ((x,y) ∈ D ∨ (y,x) ∈ D) ∧ A y x

theorem out (a : region fs A) (k : f ∈ fs) (j : (x,y) ∈ sides f)
    (u : ¬A x y) : outside A f := by
  obtain ⟨i,l,h⟩ := f
  have t : CyclicFace fs i l h := .inl k
  have r := a _ _ _ t
  have s := a _ _ _ (rotate t)
  intro b c p
  simp only [sides,List.mem_cons,List.not_mem_nil,Prod.mk.injEq] at j p
  grind only

theorem none (p : ∀ x y, ¬ A x y) (fs : List (Face V)) (Q : Face V → Int) :
    mass fs Q A = 0 := by
  induction fs with
  | nil => rfl
  | cons _ _ ih => simp [mass_cons,ih,hit,p]

theorem extra (m : sheet G v Y fs) (i : f ∈ fs) (h : outside A f) (Q : Face V → Int) :
    mass fs Q (join A (FaceCuts.singleton f)) = mass fs Q A + Q f := by
  have t := mass_add fs Q A (FaceCuts.singleton f)
  have k : ∀ x y, ¬meet A (FaceCuts.singleton f) x y := fun _ _ r => h _ _ r.2 r.1
  rwa [none k fs Q,Int.zero_add,one_mass m i] at t

theorem edge_neg (m : sheet G v Y fs) (d : insideList Y fs D) (c : paid (cut G v) Y P W)
    (t : saturates D A W) (h : outside A f) (p : touches D A f) :
    ∃ x y, (x,y) ∈ sides f ∧ W x y = -1 := by
  obtain ⟨x,y,k,l,r⟩ := p
  have n := t y x l.symm r (h _ _ k)
  have u : (cut G v).edge x y := l.elim (OddFlow.edgeOf m d)
    (fun j => (cut G v).symm (OddFlow.edgeOf m d j))
  rw [c.2.1 _ _ u] at n
  exact ⟨x,y,k,by omega⟩

theorem one (c : paid G Y P W) (i : ∃ x y, (x,y) ∈ sides f ∧ W x y = -1) :
    row W f ≤ 1 := by
  obtain ⟨x,y,z⟩ := f
  obtain ⟨u,v₁,j,k⟩ := i
  have r := (c.1 x y).2
  have s := (c.1 y z).2
  have t := (c.1 z x).2
  rw [row_at]
  simp only [sides,List.mem_cons,List.not_mem_nil,Prod.mk.injEq] at j
  grind only

end Xinghan.Joint.TopCut
