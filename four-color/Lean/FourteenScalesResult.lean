import FourteenScalesCount

/-! 长度的可分辨层数给出精确容量，包括不连续的层和空表。 -/

namespace Xinghan.Joint.Scales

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

open Xinghan.Joint.Gauge (parity)
variable {α β γ δ ι κ : Int} {q r n : Nat} {c₁ c₂ : Color}
open Xinghan.Joint.Lattice (Point norm drop push read tetra origin level peel plots)
variable {P Q : Point} {D E : List Bool}

def uses (G : Graph V) (N : Nat) := ∃ c : V → Fin N, ∀ x y, G.edge x y → c x ≠ c y

def basis (D : List Bool) (i : Fin (4^width D)) :=
  encode D (nameOf (width D) i)

def code (D : List Bool) (P : Point) := numberOf (width D) (decode D P)

theorem preserve (D : List Bool) (i : Fin (4^width D)) : code D (basis D i) = i := by
  unfold basis code
  rw [inverse,back_number]

theorem different {i j : Fin (4^width D)} (e : i ≠ j) :
    admissible D (norm (basis D i) (basis D j)) := by
  apply realize
  intro k
  exact e (by rw [← back_number _ i,← back_number _ j,k])

theorem distinguishes (h : admissible D (norm P Q)) : code D P ≠ code D Q := by
  intro i
  have t := congrArg (nameOf (width D)) i
  rw [code,code,back,back] at t
  exact separate h t

theorem exact (G : Graph V) (D : List Bool) :
    plots G (admissible D) ↔ uses G (4^width D) := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨code D ∘ p,fun _ _ e => distinguishes (h _ _ e)⟩
  rintro ⟨p,h⟩
  exact ⟨basis D ∘ p,fun _ _ e => different (h _ _ e)⟩

def complete (n : Nat) : Graph (Fin n) :=
  ⟨fun x y => x ≠ y,fun e => Ne.symm e,fun _ e => e rfl⟩

theorem enough (D : List Bool) : plots (complete (4^width D)) (admissible D) :=
  ⟨basis D,fun _ _ e => different e⟩

theorem lower (h : uses (complete q) n) : q ≤ n := by
  obtain ⟨c,k⟩ := h
  have nd : ((List.finRange q).map c).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun i => k _ _ i))
  have u : (List.finRange q).map c ⊆ List.finRange n := fun _ _ => List.mem_finRange _
  have t := nd.length_le_of_subset u
  rwa [List.length_map,List.length_finRange,List.length_finRange] at t

theorem sharp (D : List Bool) :
    plots (complete (4^width D)) (admissible D) ∧
    ∀ n, uses (complete (4^width D)) n → 4^width D ≤ n :=
  ⟨enough D,fun _ => lower⟩

end Xinghan.Joint.Scales
