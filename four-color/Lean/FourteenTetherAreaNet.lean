import FourteenTetherAreaLift

/-! 二倍有向面积只取决于两条边上各自的坐标差。删去内部不与外圈同号连通的分量，可以逐个面比较新旧面积。 -/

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

theorem determinant (J K : V → Int) (x y z : V) :
    Area.twice J K x y z =
    (J y - J x) * (K z - K y) - (J z - J y) * (K y - K x) := by
  unfold Area.twice Area.wedge
  grind only

theorem cut_face (a : follows G p Q) (b : follows G q R') (u : reads G Q p J)
    (w : reads G R' q K') (t : tri G x y z) :
    Area.twice J K' x y z = if whole Q x y z ∧ whole R' x y z
      then Area.twice (readOne p) (readOne q) x y z else 0 := by
  rw [determinant,determinant,u _ _ t.1,w _ _ t.2.1,u _ _ t.2.1,w _ _ t.1]
  by_cases h : whole Q x y z
  · by_cases g : whole R' x y z
    · simp only [h,g,and_self,ite_true,yes h.1 h.2.1,yes h.2.1 h.2.2,yes g.1 g.2.1,
        yes g.2.1 g.2.2]
    have j := off_face b t g
    simp [g,j.1,j.2.1]
  have j := off_face a t h
  simp [h,j.1,j.2.1]

def hold (G : Graph V) (Y : Seat → V) (p q : V → Bool) (x y z : V) :=
  whole (tiedTo G Y p) x y z ∧ whole (tiedTo G Y q) x y z

noncomputable def kept (G : Graph V) (Y : Seat → V) (p q : V → Bool) (x y z : V) :=
  if hold G Y p q x y z then Area.twice (readOne p) (readOne q) x y z else 0

theorem same_border (a : ∀ i, J (Y i) = readOne p (Y i))
    (b : ∀ i, K' (Y i) = readOne q (Y i)) :
    Stream.total (border Y) (Area.wedge J K') =
    Stream.total (border Y) (Area.wedge (readOne p) (readOne q)) := by
  simp only [Stream.total,border,List.map_cons,List.map_nil,Area.wedge,a,b]

theorem conserved (m : sheet G v Y fs) (p q : V → Bool) :
    Area.add_faces fs (kept (cut G v) Y p q) =
    Stream.total (border Y) (Area.wedge (readOne p) (readOne q)) := by
  have a := follows_tied (cut G v) Y p
  have b := follows_tied (cut G v) Y q
  obtain ⟨J,u,c⟩ := primitive m a (starts _ _ _)
  obtain ⟨K',w,d⟩ := primitive m b (starts _ _ _)
  rw [← same_border c d,← Surgery.side_sum m.shortest.1 (Area.wedge_skew _ _),Area.sum]
  refine congrArg List.sum (List.map_congr_left ?_)
  rintro ⟨x,y,z⟩ h
  change kept _ _ _ _ x y z = Area.twice J K' x y z
  rw [cut_face a b u w (show tri (cut G v) x y z from m.shortest.1.1 _ h)]
  unfold kept hold
  split <;> simp_all only

end Xinghan.Joint.TetherArea
