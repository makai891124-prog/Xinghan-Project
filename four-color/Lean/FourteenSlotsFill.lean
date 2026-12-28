import FourteenSlotsChoice

/-! 首位等价于每面挑出一条零边。要求它包括全部标记，就成为固定标记的同时补全条件。 -/

namespace Xinghan.Joint.Slots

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

def completion (G : Graph V) (Y : Seat → V) (fs : List (Face V)) (D : List (Edge V))
    (T : V → V → Int) (i : Seat) :=
  ∃ W, choice G fs W ∧ pairOnly Y i W ∧ includes D T W

def compatibleWith (Y : Seat → V) (fs : List (Face V)) (D : List (Edge V))
    (T : V → V → Int) (i : Seat) :=
  ∃ μ, lone Y i μ ∧ thin fs μ ∧ Prescribe.fits D T μ

theorem two_values (m : sheet G v Y fs) (a : choice (cut G v) fs W)
    (h : ∀ x y, (cut G v).edge x y → (W x y = 0 ↔ μ x = μ y)) : thin fs μ := by
  intro x y z n
  obtain ⟨e,j,k⟩ := tri_edges m.shortest.1.1 n
  have t := a.two _ _ _ n
  rw [row_at] at t
  by_cases l : μ x = μ y
  · refine Or.inr (fun r => ?_)
    rw [(h _ _ e).mpr l,(h _ _ j).mpr r,(h _ _ k).mpr (l.trans r).symm] at t
    omega
  exact Or.inl l

theorem raw (m : sheet G v Y fs) (d : insideList Y fs D) :
    completion (cut G v) Y fs D T i₁ ↔ compatibleWith Y fs D T i₁ := by
  constructor
  · rintro ⟨W,a,b,c⟩
    obtain ⟨μ,k,r⟩ := normalize m a b
    refine ⟨μ,k,two_values m a r,fun x y i e => ?_⟩
    exact (r _ _ (OddFlow.edgeOf m d i)).mp (c _ _ i e)
  rintro ⟨μ,k,r,b⟩
  refine ⟨_,encode r _,border_bits k,fun x y i h => ?_⟩
  simp [FaceParity.diff,b _ _ i h]

theorem witness (m : sheet G v Y fs) (d : insideList Y fs D) :
    (∃ μ, lone Y i₁ μ ∧ realized (cut G v) fs D T μ) ↔
      routes fs Y D T ∧ completion (cut G v) Y fs D T i₁ := by
  rw [raw m d]
  constructor
  · rintro ⟨μ,h,t⟩
    obtain ⟨u,v₁,k⟩ := (Prescribe.exact m d).mp t
    exact ⟨k,μ,h,u,v₁⟩
  rintro ⟨k,μ,h,u,v₁⟩
  exact ⟨μ,h,(Prescribe.exact m d).mpr ⟨u,v₁,k⟩⟩

theorem exact (m : sheet G v Y fs) (d : insideList Y fs D) :
    Colorable G.edge ↔ ∃ T i, routes fs Y D T ∧ completion (cut G v) Y fs D T i := by
  constructor
  · intro h
    obtain ⟨_,⟨i,k⟩,g,a,rfl⟩ := OneSeat.split m.wheel h
    have t (x y : V) (e : (x,y) ∈ D) := (Prescribe.live_mod m d e g).symm
    exact ⟨OddFlow.current fs g,i,(witness m d).mp ⟨_,k,g,a,rfl,t⟩⟩
  rintro ⟨_,i,h⟩
  obtain ⟨μ,k,g,a,r,_⟩ := (witness m d).mpr h
  exact OneSeat.fill m.wheel ⟨i,k⟩ ⟨g,a,r⟩

end Xinghan.Joint.Slots
