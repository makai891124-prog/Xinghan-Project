import FourteenOrbitAcross

/-! 对两个首位值分别统一交换第二位，逐边标记不动。这两次选择可任意指定。 -/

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

def rename (g : V → Color) (e : Bool → Bool) : V → Color :=
  Repaint.paint g (e ∘ first g)

theorem rearrange (g : V → Color) (e : Bool → Bool) (x y : V) :
    rename g e x = rename g e y ↔ g x = g y := by
  unfold rename Repaint.paint
  simp only [Function.comp_apply,Prod.mk.injEq,Repaint.equality]
  constructor
  · rintro ⟨h,k⟩
    exact Prod.ext h (k.mp (congrArg _ h))
  intro h
  have i : first g x = first g y := congrArg Prod.fst h
  have j : second g x = second g y := congrArg Prod.snd h
  simp only [i,j,iff_self,and_self]

theorem sound (a : Proper G.edge g) (e : Bool → Bool) : Proper G.edge (rename g e) :=
  fun _ _ i h => a _ _ i ((rearrange g e _ _).mp h)

theorem preserved (m : sheet G v Y fs) (d : insideList Y fs D)
    (a : Proper (cut G v).edge g) (r : records fs D T g) (e : Bool → Bool) :
    records fs D T (rename g e) := by
  intro x y i
  obtain ⟨⟨z,n⟩,⟨w,f⟩⟩ := OddFlow.sidesOf d i
  rw [← r _ _ i,OddFlow.live m a n f,OddFlow.live m (sound a e) n f]
  change (first g x = first g y ∧ rename g e z ≠ rename g e w) ↔ _
  simp only [ne_eq,rearrange]

def assign (g : V → Color) (x y : V) (i j l : Bool) :=
  if l = first g x then decide (second g x ≠ i) else decide (second g y ≠ j)

theorem force (a b : Bool) : Repaint.change (decide (a ≠ b)) a = b := by
  by_cases e : a = b
  · simp [Repaint.change,e]
  simp [Repaint.change,e]
  exact Bool.eq_not_of_ne e

theorem prescribed (g : V → Color) (e : first g x ≠ first g y) (i j : Bool) :
    second (rename g (assign g x y i j)) x = i ∧ second (rename g (assign g x y i j)) y = j := by
  change Repaint.change (assign g x y i j (first g x)) (second g x) = i ∧
    Repaint.change (assign g x y i j (first g y)) (second g y) = j
  unfold assign
  rw [ite_eq_left rfl,ite_eq_right (Ne.symm e)]
  exact ⟨force _ _,force _ _⟩

end Xinghan.Joint.Orbit
