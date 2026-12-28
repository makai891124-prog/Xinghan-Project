import FourteenOrbitCalibrate

/-! 给一个首位场、一份标记和一条异位边。边的两个端点可以任意定第二位，其余支撑点全部唯一。 -/

namespace Xinghan.Joint.Orbit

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
variable {g₁ g₂ : V → Color} {b₀ b₁' t₁ t₂ : Bool}
open Xinghan.Joint.Crease (side)

def calibrated (G : Graph V) (fs : List (Face V)) (D : List (Edge V))
    (T : V → V → Int) (μ : V → Bool) (x y : V) (i j : Bool) (g : V → Color) :=
  Proper G.edge g ∧ first g = μ ∧ records fs D T g ∧ second g x = i ∧ second g y = j

theorem choose (m : sheet G v Y fs) (d : insideList Y fs D)
    (r : realized (cut G v) fs D T μ) (k : μ x ≠ μ y) (i j : Bool) :
    ∃ g, calibrated (cut G v) fs D T μ x y i j g := by
  obtain ⟨g,a,h,t⟩ := r
  have u : first g x ≠ first g y := by rwa [h]
  exact ⟨_,sound a (assign g x y i j),h,preserved m d a t _,prescribed g u i j⟩

theorem unique (m : Completion.scene G s v Y fs) (d : insideList Y fs D)
    (n : side fs x y z) (k : μ x ≠ μ y)
    (h : calibrated (cut G v) fs D T μ x y t₁ t₂ g)
    (j : calibrated (cut G v) fs D T μ x y t₁ t₂ g₁) :
    ∀ a ∈ s.erase v, g a = g₁ a := by
  obtain ⟨a,h,p,u,r⟩ := h
  obtain ⟨b,l,q,i,w⟩ := j
  have f := h.trans l.symm
  have c := transfer (StripFlow.underlying m) d a b f p q
  have x₁ : g x = g₁ x := Prod.ext (congrFun f x) (u.trans i.symm)
  have y₁ : g y = g₁ y := Prod.ext (congrFun f y) (r.trans w.symm)
  have z₁ := incident m a b f n x₁ y₁ (by rwa [h])
  intro p₁ t
  obtain ⟨u₁,v₁,e⟩ := (m.sites.2 p₁).mp t
  exact (Crease.all_faces m (propagation m a b f c) n ⟨x₁,y₁,z₁⟩
    (show side fs p₁ u₁ v₁ from Or.inl e)).1

theorem four (m : Completion.scene G s v Y fs) (d : insideList Y fs D)
    (n : side fs x y z) (k : μ x ≠ μ y)
    (r : thin fs μ ∧ fits D T μ ∧ routes fs Y D T) (i j : Bool) :
    ∃ g, calibrated (cut G v) fs D T μ x y i j g ∧
      ∀ g₁, calibrated (cut G v) fs D T μ x y i j g₁ → ∀ a ∈ s.erase v, g a = g₁ a := by
  have w := StripFlow.underlying m
  obtain ⟨g,h⟩ := choose w d ((Prescribe.exact w d).mpr r) k i j
  exact ⟨g,h,fun _ l => unique m d n k h l⟩

end Xinghan.Joint.Orbit
