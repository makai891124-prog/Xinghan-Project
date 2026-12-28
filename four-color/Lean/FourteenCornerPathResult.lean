import FourteenCornerPathRim

/-! 给定选面表，不再需要遍历核向量即可用角路径判断单独可分的位置。 -/

namespace Xinghan.Joint.CornerPath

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

theorem identical (w : Completion.scene G s v Y fs) (u : ts.Sublist fs) (i j : Seat) :
    tied (ts.flatMap sides) (Y i) (Y j) ↔
      joined fs (surface G v (s.erase v) (ts.flatMap sides))
        (Slot.base (Y i)) (Slot.base (Y j)) := by
  obtain ⟨a,b,h,c,k⟩ := from_faces w u
  rw [← boundary w a b h c]
  exact ⟨fun t p m => t p ((k p).mpr m),fun t p m => t p ((k p).mp m)⟩

def isolated (fs : List (Face V)) (D : List (Edge V)) (Y : Seat → V) (i : Seat) :=
  ∀ j, joined fs D (Slot.base (Y i)) (Slot.base (Y j)) → j = i

noncomputable def count (fs : List (Face V)) (D : List (Edge V)) (Y : Seat → V) :=
  five (fun i => mark (isolated fs D Y i))

theorem identifies (w : Completion.scene G s v Y fs) (u : ts.Sublist fs) (i : Seat) :
    SingleSeat.single (ts.flatMap sides) Y i ↔
    isolated fs (surface G v (s.erase v) (ts.flatMap sides)) Y i := by
  simp only [SingleSeat.single,isolated,identical w u]

theorem number (w : Completion.scene G s v Y fs) (u : ts.Sublist fs) :
    SingleSeat.singles (ts.flatMap sides) Y =
      count fs (surface G v (s.erase v) (ts.flatMap sides)) Y := by
  simp only [SingleSeat.singles,count,identifies w u]

theorem independent (w : Completion.scene G s v Y fs) (u : ts.Sublist fs) :
    OuterKernel.realized (s.erase v) (ts.flatMap sides) Y ρ ↔
    ∀ i j, joined fs (surface G v (s.erase v) (ts.flatMap sides))
      (Slot.base (Y i)) (Slot.base (Y j)) → ρ i = ρ j := by
  rw [← OuterKernel.faces w u]
  simp only [OuterKernel.compatible,identical w u]

end Xinghan.Joint.CornerPath
