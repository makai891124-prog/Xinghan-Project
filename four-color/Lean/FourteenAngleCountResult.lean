import FourteenAngleCountCode

/-! 每一个实际出现的连通簇给出恰好一个二值自由度。所有交叠路径共享标价，绝无重复计重。 -/

namespace Xinghan.Joint.AngleCount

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

theorem count (C : Weave Λ V fs D) {P : (V → Bool) → Prop}
    (w : Completion.scene G s v Y fs) (j : presents (cut G v) E)
    (d : simple E) (u : D.Sublist E) (c : closed D)
    (a : realizesAll (cut G v) Y C P) :
    acc (switchCube (s.erase v)) (fun p => mark (P p)) = 2 ^ (labels E C).length := by
  let T := fun k p => kernel D p ∧ represents (cut G v) Y (readAs C k) p
  refine sum_both _ _ (w.supp.1.erase v) (nodup _) P T ?_ ?_ ?_
  · exact fun k _ p _ h => a.2.1 k p h.1 h.2
  · intro k _
    obtain ⟨p,m,h,r⟩ := AngleField.backward w j d u c (readAs C k)
    refine ⟨p,m,⟨h,r⟩,fun q t b => AngleField.vertex w b.2 r ?_ t m⟩
    exact fun _ _ _ => ⟨rfl,rfl⟩
  intro p _ h
  obtain ⟨M,f⟩ := AngleField.forward w j d u c (a.1 p h)
  obtain ⟨k,m,b⟩ := represent w j (a.2.2 p M h f) f
  exact ⟨k,m,⟨a.1 p h,b⟩,fun t l r => injective C j l m (AngleField.unique w r.2 b)⟩

noncomputable def totalClasses (fs : List (Face V)) (E D : List (Edge V)) :=
  (labels E (classes fs D)).length

theorem kernel_count (w : Completion.scene G s v Y fs) (j : presents (cut G v) E)
    (d : simple E) (u : D.Sublist E) (c : closed D) :
    size (s.erase v) D = 2 ^ totalClasses fs E D := by
  refine count (classes fs D) (P := kernel D) w j d u c ⟨fun _ h => h,fun _ _ h _ => h,?_⟩
  exact fun _ M _ _ _ _ h => CornerPath.constant M (CornerPath.equivalent.mp h)

end Xinghan.Joint.AngleCount
