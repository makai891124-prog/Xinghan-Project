import FourteenTwinNumbersResult

/-! 若每条三角面上的边都至多改变一个坐标，则每个面在这两个坐标中的有向面积为零。外圈绕方格一圈时不可能。 -/

namespace Xinghan.Joint.SquareTurn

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

def thin (p q : V → Bool) (x y : V) := p x = p y ∨ q x = q y

def line (p q : V → Bool) (x y z : V) :=
  (p x = p y ∧ p y = p z) ∨ (q x = q y ∧ q y = q z)

theorem collinear (h : thin p q x y) (i : thin p q y z) (j : thin p q z x) :
    line p q x y z := by
  unfold thin at h i j
  unfold line
  grind only

noncomputable def readOne (p : V → Bool) := fun x => one (p x)

theorem vanishes (h : line p q x y z) :
    Area.twice (readOne p) (readOne q) x y z = 0 := by
  rcases h with ⟨e,f⟩|⟨e,f⟩ <;>
    simp only [Area.twice,Area.wedge,readOne,e,f] <;> omega

theorem all_faces (g : Surface G.edge Y fs)
    (a : ∀ x y z, tri G x y z → line p q x y z) :
    Stream.total (border Y) (Area.wedge (readOne p) (readOne q)) = 0 := by
  rw [← Surgery.side_sum g (Area.wedge_skew _ _),Area.sum]
  refine sum_zero ?_
  rintro ⟨x,y,z⟩ m
  exact vanishes (a x y z (g.1 _ m))

theorem rim (h : trace Y p = beside .p) (k : trace Y q = beside .q) :
    Stream.total (border Y) (Area.wedge (readOne p) (readOne q)) = 2 := by
  have m (i) : p (Y i) = beside .p i := congrFun h i
  have n (i) : q (Y i) = beside .q i := congrFun k i
  simp only [Stream.total,border,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Area.wedge,readOne,m,n]
  rfl

theorem turn (g : Surface G.edge Y fs) (h : trace Y p = beside .p)
    (k : trace Y q = beside .q) :
    ∃ x y z, tri G x y z ∧ ¬ line p q x y z := by
  refine Classical.byContradiction fun h' => ?_
  have a : ∀ x y z, tri G x y z → line p q x y z := by
    intro x y z t
    refine Classical.byContradiction fun u => ?_
    exact h' ⟨_,_,_,t,u⟩
  have m := (rim h k).symm.trans (all_faces g a)
  omega

end Xinghan.Joint.SquareTurn
