import FourteenTetherAreaStream

/-! 沿边恢复整数势，固定外圈一个起点的常数以后，五处的原读数全部保留。 -/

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

theorem flat (a : follows G p Q) (m : Surface G.edge Y fs) :
    Gauge.flat fs 0 (current Q p) := by
  intro x y z e
  have t : tri G x y z := by
    rcases e with h|h|h
    · exact m.1 _ h
    · have k := m.1 _ h
      exact ⟨k.2.2,k.1,k.2.1⟩
    have k := m.1 _ h
    exact ⟨k.2.1,k.2.2,k.1⟩
  by_cases k : whole Q x y z
  · rw [yes k.1 k.2.1,yes k.2.1 k.2.2,yes k.2.2 k.1]
    simp only [Int.zero_dvd]
    omega
  have g := off_face a t k
  rw [g.1,g.2.1,g.2.2]
  exact Int.dvd_zero _

def reads (G : Graph V) (Q : V → Prop) (p : V → Bool) (J : V → Int) :=
  ∀ x y, G.edge x y → J y - J x = current Q p x y

theorem primitive (m : sheet G v Y fs) (a : follows (cut G v) p Q)
    (b : ∀ i, Q (Y i)) :
    ∃ J, reads (cut G v) Q p J ∧ ∀ i, J (Y i) = readOne p (Y i) := by
  obtain ⟨k,e⟩ := StripFlow.integral m 0 _ (skew _ _ _) (flat a m.shortest.1)
  let J := fun x => k x - k (Y .p) + readOne p (Y .p)
  have h : reads (cut G v) Q p J := by
    intro x y t
    have u := e x y t
    simp only [Int.zero_dvd] at u
    unfold J
    omega
  refine ⟨J,h,?_⟩
  have u (i : Seat) (g : J (Y i) = readOne p (Y i)) :
      J (Y (next i)) = readOne p (Y (next i)) := by
    have d := h _ _ (m.wheel.edge i)
    rw [yes (b _) (b _)] at d
    omega
  have k₀ : J (Y .p) = readOne p (Y .p) := by simp [J]
  intro i
  cases i
  · exact k₀
  · exact u .p k₀
  · exact u .q (u .p k₀)
  · exact u .r (u .q (u .p k₀))
  exact u .s (u .r (u .q (u .p k₀)))

end Xinghan.Joint.TetherArea
