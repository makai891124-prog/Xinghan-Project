import FourteenMirrorFaceEdge

/-! 只给相邻时刻相容的五份报告。三角面若有非零面积，其同号边的五个记录必为正读倒读相同。 -/

namespace Xinghan.Joint.MirrorFace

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

def mirror (p r _t₀ q t : V → Bool) (x y z : V) :=
  equalOn p t x y z ∧ equalOn r q x y z

theorem necessary (pr : clean p r x y z) (re : clean r t₀ x y z)
    (qe : clean q t₀ x y z) (qt : clean q t x y z)
    (h : ¬line (combine p q t) (combine q r t₀) x y z) :
    mirror p r t₀ q t x y z := by
  have e : ¬clean p t x y z :=
    fun pt => h (SquareTurn.one_line pr pt qt qe re)
  have k : ¬clean q r x y z :=
    fun qr => h (.inr (SquareTurn.constant qr qe re))
  exact ⟨sync (SquareTurn.varies pr) (SquareTurn.varies (SquareTurn.symm qt)) e,
    sync (SquareTurn.varies re) (SquareTurn.varies qe) (fun u => k (SquareTurn.symm u))⟩

theorem rewrite_x (p q t : V → Bool) (x : V) :
    combine p q t x = ((p x ^^ t x) ^^ q x) := by
  unfold combine
  exact Bool.xor_right_comm _ _ _

theorem rewrite_y (r t₀ q : V → Bool) (x : V) :
    combine q r t₀ x = ((r x ^^ q x) ^^ t₀ x) := by
  simp [combine,Bool.xor_comm]

theorem distinct (qe : apart q t₀ x y)
    (a : (p x ^^ t x) = (p y ^^ t y)) (b : (r x ^^ q x) = (r y ^^ q y)) :
    apart (combine p q t) (combine q r t₀) x y := by
  unfold SquareTurn.apart
  rw [rewrite_x,rewrite_x p q t y,rewrite_y,rewrite_y r t₀ q y,a,b]
  rcases qe with k|k
  · exact .inl (fun h => k ((AngleField.both h).mp rfl))
  exact .inr (fun h => k ((AngleField.both h).mp rfl))

theorem active (qe : clean q t₀ x y z) (m : mirror p r t₀ q t x y z) :
    clean (combine p q t) (combine q r t₀) x y z :=
  ⟨distinct qe.1 m.1.1 m.2.1,distinct qe.2.1 m.1.2 m.2.2,
    distinct qe.2.2 (m.1.1.trans m.1.2).symm (m.2.1.trans m.2.2).symm⟩

end Xinghan.Joint.MirrorFace
