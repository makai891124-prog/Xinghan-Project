import FourteenCutPathCorner

/-! 逐步相加。内侧相反出现只保留总和，端点保留正负各一个单位。 -/

namespace Xinghan.Joint.CutPath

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
variable {p q : V → Int}

open Xinghan.Joint.FanField
variable {σ τ ρ : V → V → V → Int} {g : V → Color}
open Xinghan.Shadow (next atSeat)
open Xinghan.Fixed (pos)
open Xinghan.Joint.SignField
variable {o : Seat} {Q R S T : Seat → Int} {m n h : Int}
open Xinghan.Joint.RimSignal
variable {r t : Int}
open Xinghan.Joint.Winding
open Xinghan.Joint.TripleField
open Xinghan.Joint.Clusters (part)
variable {A B C : V → V → V → Prop} {θ : V → V → V → Int}
open Xinghan.Joint.Pieces
variable {e f : Edge V}
open Xinghan.Joint.Axis
variable {i j i₁ i₂ i₃ i₄ : Seat} {α β : Int} {J K : V → V → Int}
variable {F : V → V → Prop} {g₁ : Edge V}

structure current (fs : List (Face V)) (F : V → V → Prop) (e f : Edge V)
    (J : V → V → Int) : Prop where
  balance : ∀ a b, J a b + J b a = pin e a b - pin f a b
  face : ∀ a b c, CyclicFace fs a b c → J a b + J b c + J c a = 0
  outside : ∀ a b, (a,b) ∉ fs.flatMap sides → J a b = 0
  off : ∀ a b, ¬F a b → J a b = 0

theorem skip (F : V → V → Prop) (fs : List (Face V)) {e f : Edge V}
    (p : ∀ a b, pin e a b = pin f a b) : current fs F e f (fun _ _ => 0) :=
  ⟨fun i j => by rw [p]; omega,fun _ _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩

theorem current.add (a : current fs F e f J) (b : current fs F f g₁ K) :
    current fs F e g₁ (fun x y => J x y + K x y) := by
  constructor
  · intro i j
    have u := a.balance i j
    have t := b.balance i j
    omega
  · intro i j k s
    have u := a.face _ _ _ s
    have t := b.face _ _ _ s
    omega
  · intro i j n
    rw [a.outside _ _ n,b.outside _ _ n,Int.zero_add]
  intro i j n
  rw [a.off _ _ n,b.off _ _ n,Int.zero_add]

theorem current.reverse (a : current fs F e f J) :
    current fs F f e (fun x y => -J x y) := by
  constructor
  · intro i j
    have := a.balance i j
    omega
  · intro i j k t
    have := a.face _ _ _ t
    omega
  · intro i j n
    rw [a.outside _ _ n]
    rfl
  intro i j n
  rw [a.off _ _ n]
  rfl

theorem unit (m : Completion.scene G s v Y fs) (t : CyclicFace fs x y z)
    (a : F x y) (b : F z x) :
    current fs F (x,y) (x,z) (fun i j => dot x y i j - dot z x i j) := by
  constructor
  · intro i j
    simp only [pin,dot]
    grind only
  · exact fun _ _ _ f => across m t f
  · intro i j n
    have p := mem t
    have q := mem (rotate (rotate t))
    unfold dot
    grind only
  intro i j n
  unfold dot
  grind only

end Xinghan.Joint.CutPath
