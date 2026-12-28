import FourteenMirrorFaceResult

/-! 同一读数的相邻点必须一起取舍。选中区域的内边保留原差，其他边记零，每张三角面仍有零环流。 -/

namespace Xinghan.Joint.TetherArea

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

open Relative (one)
open Xinghan.Fixed (switchCube raiseBit cube_off cube_matches)
open Xinghan.SignCube (sum_add sum_swap sum_scale sum_zero)

variable {X Y' : Type} {xs : List X} {f g : X → Int} {p q t : V → Bool}

open SignedSum

open AdjacencySum (simple link)
variable {r : V → Bool} {f₀ g₀ : V → Int}

open IndependentFields (shift translate member)
open KernelThreads (tied)
open Probes (character)
open PairReading (read)
variable {t₀ : V → Bool} {χ : (V → Bool) → Int}

open Alternating (form realizes)
variable {f₁ : Face V} {D' : List (Edge V)}

open FacePair (flip)
open AdjacencySum (presents)
open TriangleMass (number)

open TriangleRatio (free)
open FaceExpansion (weight signed partition)
variable {f₂ : Face V}

open IndependentFields (completions)
open FiveMoment (level minority)
open FiveProbes (five)
open Xinghan.Shadow (next)
variable {F₁ : (V → Bool) → Int}

open Xinghan.Fixed (pos)
open Xinghan.Shadow (atSeat)
open TriangleRatio (fixedEdge)
open MarkedFaces (fixedPairs edgeSum)
variable {us vs : List (Face V)} {i₁ i₂ i₃ : Seat}


open DiskDual (diff)
open CornerSum (Weave along)
open KernelThreads (family weave fields corner pattern)
variable {I R : Type} {χ₁ : R → Int} {π : R → Bool}
  {φ : I → V → Bool} {ψ : I → V → V → Int}
  {C₀ : Weave R V fs D} {ρ τ : Seat → Bool}

open OuterKernel (trace)
variable {P₀ Q₀ : V → V → V → Prop}

open CornerPath (Slot joined value classes)
open CornerPath.Slot (first last)
variable {i₀ j₀ k₀ : Slot V} {A₀ B₀ : Slot V → Bool} {os : List (Slot V)}

variable {M N : Weave Bool V fs D} {V₀ : Type} {v₀ : V₀} {j₁ : Seat}

open AngleField (represents readAs sameOn)
open SingleSeat (plain constantWeight)
variable {Λ : Type} {K : List Λ} {a₁ b₁ : Λ} {κ μ : Λ → Bool} {δ : Bool}

open AngleCount (Tag labels coarser realizesAll totalClasses)
open CornerPath (surface)
variable {α β : Tag V}

open InnerCount (loops)
open MarkedFaces (localWeight mass block)
variable {ts₀ : List (Face V)}

open MixedFaces (mixed varies retained amount)
variable {C : Weave Λ V fs D}

open Xinghan.Fixed (Wheel Good)
open Chambers (tri)
variable {i₁' i₂' i₃' : Seat}
variable {P₁ : V → Prop} {ε : Bool} {α₁ β₁ : V → Color}

open AgreeSwitch (admissible part region flipAt)
variable {I₁ : Seat → V}

open WeakBoundary (pairAt)
open Xinghan.Fixed (cube_nodup)
variable {ω : (V → Bool) × (V → Bool)} {R₀ : V → Bool}
  {α₂ β₂ : Bool}

open TwinField (patch total bucket turn accepts)
variable {p₁ q₁ : Seat → Bool}

open TwinNumbers (beside beyond)
open StripFlow (sheet)
variable {φ₁ φ₂ : Seat → V → Bool}
  {b₁' b₂' b₃' b₄' b₅' : Bool}

open SquareTurn (clean compatible combine line readOne apart)
variable {F₂ : V → V → V → Int} {F₃ : V → V → V → Prop}

open MirrorFace (chain mirror score)
variable {J K' : V → Int} {Q R' : V → Prop}

def follows (G : Graph V) (p : V → Bool) (Q : V → Prop) :=
  ∀ x y, G.edge x y → p x = p y → Q x → Q y

def tiedTo (G : Graph V) (Y : Seat → V) (p : V → Bool) (x : V) :=
  ∃ i, Walk G.edge (fun y => p y = p x) (Y i) x

theorem follows_tied (G : Graph V) (Y : Seat → V) (p : V → Bool) :
    follows G p (tiedTo G Y p) := by
  rintro x y e h ⟨i,t⟩
  rw [h] at t
  exact ⟨i,.step t (.inl e) rfl⟩

theorem starts (G : Graph V) (Y : Seat → V) (p : V → Bool) (i : Seat) :
    tiedTo G Y p (Y i) := ⟨i,.start rfl⟩

noncomputable def current (Q : V → Prop) (p : V → Bool) (x y : V) :=
  if Q x ∧ Q y then readOne p y - readOne p x else 0

def whole (Q : V → Prop) (x y z : V) := Q x ∧ Q y ∧ Q z

theorem yes (a : Q x) (b : Q y) :
    current Q p x y = readOne p y - readOne p x := by simp [current,a,b]

theorem restricted (a : follows G p Q) (t : tri G x y z) (n : ¬whole Q x y z) :
    current Q p x y = 0 := by
  unfold current
  split
  · rename_i h
    have e : p x ≠ p z := fun i => n ⟨h.1,h.2,a x z (G.symm t.2.2) i h.1⟩
    have f : p y ≠ p z := fun i => n ⟨h.1,h.2,a y z t.2.1 i h.2⟩
    simp only [readOne,Gauge.bit_unique (Ne.symm f) (Ne.symm e),Int.sub_self]
  rfl

theorem off_face (a : follows G p Q) (t : tri G x y z) (n : ¬whole Q x y z) :
    current Q p x y = 0 ∧ current Q p y z = 0 ∧ current Q p z x = 0 :=
  ⟨restricted a t n,
    restricted a ⟨t.2.1,t.2.2,t.1⟩ (fun h => n ⟨h.2.2,h.1,h.2.1⟩),
    restricted a ⟨t.2.2,t.1,t.2.1⟩ (fun h => n ⟨h.2.1,h.2.2,h.1⟩)⟩

theorem skew (G : Graph V) (Q : V → Prop) (p : V → Bool) :
    Gauge.skew G 0 (current Q p) := by
  intro x y _
  simp only [current,show Q y ∧ Q x ↔ Q x ∧ Q y from and_comm]
  split <;> simp <;> omega

end Xinghan.Joint.TetherArea
