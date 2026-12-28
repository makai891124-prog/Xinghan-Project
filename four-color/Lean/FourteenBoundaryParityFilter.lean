import FourteenFaceExpansionResult

/-! 一批带方向的三角形消去反向共同边。每一条剩下的无向边只计一次。 -/

namespace Xinghan.Joint.BoundaryParity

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


def hit (D : List (Edge V)) (x y : V) : Prop :=
  ((x,y) ∈ D ∧ (y,x) ∉ D) ∨ ((x,y) ∉ D ∧ (y,x) ∈ D)

noncomputable def keep (E D : List (Edge V)) : List (Edge V) :=
  E.filter (fun e => decide (hit D e.1 e.2))

theorem kept : (x,y) ∈ keep E D ↔ (x,y) ∈ E ∧ hit D x y := by
  simp [keep]

theorem sub (E D : List (Edge V)) : (keep E D).Sublist E := List.filter_sublist

theorem written (E D : List (Edge V)) (W : V → V → Int) :
    total (keep E D) W = total E (fun x y => mark (hit D x y) * W x y) := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    obtain ⟨x,y⟩ := e
    unfold keep at ih ⊢
    by_cases t : hit D x y <;> simp [t,mark,total_cons,ih]

theorem read_both (d : simple E) (k : D.Nodup) (u : D ⊆ CornerSum.both E)
    (W : V → V → Int) :
    total D W = total E (fun x y => DiskDual.pad D W x y + DiskDual.pad D W y x) := by
  have w : total D (DiskDual.pad D W) = total D W :=
    total_on fun x y m => by simp [DiskDual.pad,m]
  have h : total (CornerSum.both E) (DiskDual.pad D W) = total D (DiskDual.pad D W) :=
    FaceParity.restrict_sum k (CornerSum.unique d) u
      (fun ⟨x,y⟩ _ n => by simp [DiskDual.pad,n])
  rw [CornerSum.both,total_append,Area.reversed,← total_add,w] at h
  exact h.symm

theorem parity (d : simple E) (k : D.Nodup) (u : D ⊆ CornerSum.both E)
    (w : ∀ x y, W x y = W y x) :
    total D W % 2 = total (keep E D) W % 2 := by
  rw [read_both d k u W,written]
  apply ParityMarks.total_mod
  intro x y _
  by_cases m : (x,y) ∈ D <;> by_cases n : (y,x) ∈ D <;>
    simp [DiskDual.pad,mark,hit,m,n,w x y] <;> omega

end Xinghan.Joint.BoundaryParity
