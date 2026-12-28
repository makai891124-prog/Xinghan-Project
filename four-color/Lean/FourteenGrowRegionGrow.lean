import FourteenGrowRegionErase

/-! 新表的每个索取二区域都必须同时包含原共边的两侧。旧的最小区域完整保留，且至少增加一张真实面。 -/

namespace Xinghan.Joint.GrowRegion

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
open Xinghan.Joint.FaceSwitch (bounded_at cost frame edge_out off_zero hit_one adjust)
open Xinghan.Joint.PortReach (reached)

def contains (fs : List (Face V)) (A B : V → V → Prop) :=
  ∀ i j, (i,j) ∈ fs.flatMap sides → A i j → B i j

def strict (fs : List (Face V)) (A B : V → V → Prop) :=
  contains fs A B ∧ ∃ x y, (x,y) ∈ fs.flatMap sides ∧ ¬A x y ∧ B x y

theorem together (m : sheet G v Y fs) (d : insideList Y fs D)
    (b : standard (cut G v) Y fs U) (s : cutSide D A x y)
    (k : U x y = 0) (f : full fs D (row U) B) : B x y ↔ B y x := by
  have v := s.1
  have h := edge d s
  have t := b.1.rev _ _ (FaceSwitch.present m.shortest.1.1 h)
  constructor
  · intro u
    apply Classical.byContradiction
    intro n
    have j := CommonEdge.forced m d f (show cutSide D B x y from ⟨v,u,n⟩) b
    omega
  intro u
  apply Classical.byContradiction
  intro n
  have j := CommonEdge.forced m d f (show cutSide D B y x from ⟨v.symm,u,n⟩) b
  omega

theorem old (m : sheet G v Y fs) (d : insideList Y fs D)
    (b : standard (cut G v) Y fs U) (s : cutSide D A x y)
    (t : adjust Y fs W U x y) (k : U x y = 0) (f : full fs D (row U) B) :
    full fs D (row W) B := by
  have u := together m d b s k f
  have j := SwitchCharge.formula m (edge d s) t f.1
  have e : sign B x y = 0 := by unfold sign hit; grind only
  have a := f.2
  rw [e] at j
  refine ⟨f.1,?_⟩
  unfold need at *
  omega

theorem grow (m : sheet G v Y fs) (d : insideList Y fs D)
    (a : core fs D (row W) A) (b : standard (cut G v) Y fs U)
    (s : cutSide D A x y) (t : adjust Y fs W U x y)
    (k : U x y = 0) (f : full fs D (row U) B) :
    strict fs A B := by
  have i := edge d s
  have g := old m d b s t k f
  have u : contains fs A B := fun _ _ e v => a.2 _ _ e v _ g
  have j := (together m d b s k f).mp (u _ _ i.1 s.2.1)
  exact ⟨u,y,x,i.2,s.2.2,j⟩

theorem advance (m : sheet G v Y fs) (d : insideList Y fs D)
    (a : standard (cut G v) Y fs W) (h : core fs D (row W) A)
    (s : cutSide D A x y) (n : ¬bypass (cut G v) Y W x y) :
    ∃ U, standard (cut G v) Y fs U ∧ adjust Y fs W U x y ∧ U x y = 0 ∧
      strict fs A (reached Y fs D U) := by
  have t := CommonEdge.forced m d h.1 s a
  obtain ⟨U,b,f,k⟩ := erase m a (edge d s) t n
  exact ⟨U,b,f,k,grow m d h b s f k (PortReach.least m d b).1⟩

end Xinghan.Joint.GrowRegion
