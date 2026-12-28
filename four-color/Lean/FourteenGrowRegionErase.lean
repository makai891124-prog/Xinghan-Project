import FourteenSwitchChargeTwo

/-! 若绕行至少需要三个单位，就可在交换正负面的同时把原来取满的共边改写成零。 -/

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

def standard (G : Graph V) (Y : Seat → V) (fs : List (Face V)) (W : V → V → Int) :=
  compatible G Y fs (row W) W

def bypass (G : Graph V) (Y : Seat → V) (W : V → V → Int) (x y : V) :=
  ∃ n, trip (off G x y) (fee W) Y x y n ∧ n ≤ 2

theorem edge (d : insideList Y fs D) (s : cutSide D A x y) : inner fs x y := by
  rcases s.1 with u|u
  · obtain ⟨⟨_,i⟩,⟨_,j⟩⟩ := OddFlow.sidesOf d u
    exact ⟨CutPath.mem i,CutPath.mem j⟩
  obtain ⟨⟨_,i⟩,⟨_,j⟩⟩ := OddFlow.sidesOf d u
  exact ⟨CutPath.mem j,CutPath.mem i⟩

theorem retained (a : standard G Y fs W) (t : adjust Y fs W U x y)
    (b : narrow G fs U) : standard G Y fs U := by
  refine ⟨b,?_,fun _ _ => rfl⟩
  intro i j e
  refine Eq.trans ?_ (a.2.1 _ _ e)
  have r := t.1
  simp only [border,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at e
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (r .p).symm
  · exact (r .q).symm
  · exact (r .r).symm
  · exact (r .s).symm
  exact (r .t).symm

theorem erase (m : sheet G v Y fs) (a : standard (cut G v) Y fs W)
    (i : inner fs x y) (r : W x y = 1) (n : ¬bypass (cut G v) Y W x y) :
    ∃ U, standard (cut G v) Y fs U ∧ adjust Y fs W U x y ∧ U x y = 0 := by
  have l : atLeast (off (cut G v) x y) (fee W) Y x y 3 := by
    intro b t
    have z : ¬b ≤ 2 := fun k => n ⟨b,t,k⟩
    omega
  obtain ⟨p,h,u⟩ := (RouteCost.exact (cost a.1) (by omega)).mp l
  have e := FaceSwitch.present m.shortest.1.1 i
  have w : change W x y p x y = 0 := by
    have j : x ≠ y := fun t => (cut G v).irr _ (t ▸ e)
    rw [change,r,u,hit_one j]
    rfl
  have b := frame a.1 m.shortest.1.1 (p := p) (x := x) (y := y)
    (fun _ _ k => bounded_at a.1 e h (by rw [w]; unfold small; omega) k)
  have t : adjust Y fs W (change W x y p) x y := by
    refine ⟨?_,fun _ _ => FaceSwitch.row_change _ _ _ _ _⟩
    intro j
    rw [change,off_zero (edge_out m i j),h.2 (Shadow.next j) j]
    omega
  exact ⟨_,retained a t b,t,w⟩

end Xinghan.Joint.GrowRegion
