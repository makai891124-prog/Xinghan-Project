import FourteenMirrorFaceRead

/-! 非退化的二值三角形总有一边水平或竖直。沿这条边展开，二倍有向面积为两个单位差之积。 -/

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

theorem step {i j : Bool} (e : i ≠ j) : one i - one j = 1 ∨ one i - one j = -1 := by
  rw [SquareTurn.off e]
  cases i
  · exact .inr rfl
  exact .inl rfl

theorem unit_side (a : clean p q x y z) (e : p x = p y) :
    Area.twice (readOne p) (readOne q) x y z = 1 ∨
    Area.twice (readOne p) (readOne q) x y z = -1 := by
  have m := step (a.1.resolve_left (not_not.mpr e))
  have n := step ((SquareTurn.varies a).resolve_left (not_not.mpr e))
  have f : Area.twice (readOne p) (readOne q) x y z =
      -((one (q x) - one (q y)) * (one (p y) - one (p z))) := by
    simp only [Area.twice,Area.wedge,readOne,e]
    grind only
  rw [f]
  rcases m with h|h <;> rcases n with k|k <;> simp [h,k]

theorem unit (a : clean p q x y z) :
    Area.twice (readOne p) (readOne q) x y z = 1 ∨
    Area.twice (readOne p) (readOne q) x y z = -1 := by
  by_cases e : p x = p y
  · exact unit_side a e
  rw [Area.rotated _ _ x y z]
  by_cases k : p y = p z
  · exact unit_side (SquareTurn.rotate a) k
  rw [Area.rotated _ _ y z x]
  exact unit_side (SquareTurn.rotate (SquareTurn.rotate a)) (Gauge.bit_unique k (Ne.symm e))

noncomputable def score (p r t₀ q t : V → Bool) :=
  Area.twice (readOne (combine p q t)) (readOne (combine q r t₀))

theorem rule (pr : clean p r x y z) (re : clean r t₀ x y z)
    (qe : clean q t₀ x y z) (qt : clean q t x y z) :
    let n := score p r t₀ q t x y z
    (mirror p r t₀ q t x y z ∧ (n = 1 ∨ n = -1)) ∨
    (¬ mirror p r t₀ q t x y z ∧ n = 0) := by
  by_cases m : mirror p r t₀ q t x y z
  · exact .inl ⟨m,unit (active qe m)⟩
  exact .inr ⟨m,SquareTurn.vanishes (Classical.byContradiction fun h =>
    m (necessary pr re qe qt h))⟩

end Xinghan.Joint.MirrorFace
