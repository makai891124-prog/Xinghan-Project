import FourteenAngleFieldVertex

/-! 同一顶点报告决定每个真实边上的角标价。由外侧基准出发，沿三角面传递到全盘。 -/

namespace Xinghan.Joint.AngleField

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

theorem both {a b c d : Bool} (h : (a ^^ b) = (c ^^ d)) :
    a = c ↔ b = d := by
  have k := fixed h
  exact ⟨fun e => from_xor (by rw [← k,e]; simp),fun e => from_xor (by rw [k,e]; simp)⟩

theorem advance (w : Completion.scene G s v Y fs)
    (a : represents (cut G v) Y M p) (b : represents (cut G v) Y N p)
    (t : Crease.side fs x y z) (h : agree M N x y) : agree M N y z := by
  have r (i j : V) (e : (cut G v).edge i j) :=
    both ((a.2 i j e).symm.trans (b.2 i j e))
  obtain f|f := t
  · have k := h.2
    rw [M.corner _ _ _ f,N.corner _ _ _ f] at k
    exact ⟨k,(r _ _ (Crease.side.roll (.inl f) |>.edge w)).mp k⟩
  have k := (swap h).1
  have q := Gauge.rotate (Gauge.rotate f)
  rw [← M.corner _ _ _ q,← N.corner _ _ _ q] at k
  have m : Crease.side fs z y x := .inl q
  exact swap ⟨(r _ _ (m.edge w)).mpr k,k⟩

theorem unique (w : Completion.scene G s v Y fs)
    (a : represents (cut G v) Y M p) (b : represents (cut G v) Y N p) :
    sameOn (cut G v) M N := by
  have k := (CutPath.actual w .p).2
  have h : agree M N (Y (next .p)) (Y .p) := by
    unfold agree
    rw [(M.outside _ _ k).1,(M.outside _ _ k).2,(N.outside _ _ k).1,(N.outside _ _ k).2]
    exact ⟨(a.1 _).symm.trans (b.1 _),(a.1 _).symm.trans (b.1 _)⟩
  have z : Crease.spreads fs (fun x y _ => agree M N x y) :=
    ⟨fun _ _ _ _ i => swap i,fun _ _ _ t k => advance w a b t k,fun _ _ _ _ _ _ k => k⟩
  obtain ⟨i,u⟩ := Chambers.from_edge w ((cut G v).symm (w.wheel.edge .p))
  intro x y e
  obtain ⟨j,t⟩ := Chambers.from_edge w e
  exact Crease.all_faces w z u h t

end Xinghan.Joint.AngleField
