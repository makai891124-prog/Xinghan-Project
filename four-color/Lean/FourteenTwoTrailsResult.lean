import FourteenTwoTrailsSplit

/-! 若多收一条零输入的圈边，它只会把一路的起点或终点移到 Q。两条共同的内边迹仍各负一单位。 -/

namespace Xinghan.Joint.TwoTrails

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
open Xinghan.Joint.StripFlow (markOut rises)

noncomputable def secondStart (Y : Seat → V) (A : V → V → Prop) :=
  if holds Y A .p then Y .q else Y .p

noncomputable def firstEnd (Y : Seat → V) (A : V → V → Prop) :=
  if holds Y A .q then Y .q else Y .r

theorem supply (m : sheet G v Y fs) (d : insideList Y fs D) (h : normal fs Q)
    (a : pays Y fs D Q .r .t) (bad : ¬Colorable G.edge) (c : core fs D Q A) :
    two (boundary A D) (Y .s) (secondStart Y A) (firstEnd Y A) (Y .t) := by
  intro p
  rw [balance p d c.1.1]
  obtain ⟨i,j,k,_⟩ := support m d h a bad c
  simp only [holds,Shadow.next] at i j k
  simp [total,border,readOn,hit,i,j,k,delta,secondStart,firstEnd,holds,Shadow.next]
  grind only

def common (G : Graph V) (Y : Seat → V) (fs : List (Face V)) (Q : Face V → Int)
    (E : List (Edge V)) :=
  ∀ x y, (x,y) ∈ E → G.edge x y ∧ ∀ W, compatible G Y fs Q W → W x y = 1

def fixedPair (G : Graph V) (Y : Seat → V) (fs : List (Face V)) (Q : Face V → Int)
    (A : V → V → Prop) :=
  ∃ E T, pairing (Y .s) (secondStart Y A) (firstEnd Y A) (Y .t) E T ∧ (E ++ T).Nodup ∧
    common G Y fs Q (E ++ T) ∧ ∀ x y, (x,y) ∈ E ++ T → A x y ∧ ¬A y x

theorem locked (m : sheet G v Y fs) (d : insideList Y fs D) (h : normal fs Q)
    (a : pays Y fs D Q .r .t) (bad : ¬Colorable G.edge) (c : core fs D Q A) :
    fixedPair (cut G v) Y fs Q A := by
  obtain ⟨E,T,R,k,b⟩ := split (supply m d h a bad c)
  rw [← List.append_assoc] at k
  have u := distinct (A := A) (FaceCuts.nodup m d) (fun _ _ e => FaceCuts.directed m d e)
  have f (x y : V) (e : (x,y) ∈ E ++ T) : cutSide D A x y :=
    members.mp (k.mem_iff.mpr (List.mem_append_left _ e))
  refine ⟨E,T,b,(List.nodup_append.mp (k.nodup_iff.mp u)).1,?_,fun _ _ e => (f _ _ e).2⟩
  intro x y e
  have j := f x y e
  refine ⟨?_,fun _ b => forced m d c.1 j b⟩
  exact j.1.elim (OddFlow.edgeOf m d) (fun i => (cut G v).symm (OddFlow.edgeOf m d i))

theorem all_panels (m : sheet G v Y fs) (d : insideList Y fs D)
    (t : Panel G v Y l tones g) (bad : ¬Colorable G.edge) :
    ∃ A, core fs D (row (fromPanel g)) A ∧
      fixedPair (cut G v) Y fs (row (fromPanel g)) A := by
  obtain ⟨h,a⟩ := standard m d t
  obtain ⟨A,c⟩ := smallest (limited a) h
  exact ⟨A,c,locked m d h a bad c⟩

end Xinghan.Joint.TwoTrails
