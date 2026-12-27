import ThirteenInterfaceUniversal

/-! 只要有一行的同色交接点各至多两个，所有分组的实际配对在所有行中同时固定。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube)
open Xinghan.Twin (K)
open Xinghan.Ten (border)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {α : Type} {φ ψ : α → Bits G v x l c} {χ : α → Bits G v x l c'}

variable {ι κ : Bits G v x l c' → Bits G v x l c}
variable {c'' : V → Color} {R : Panel G v x l f c''}
variable {ι' κ' : Bits G v x l c'' → Bits G v x l c}
variable {p₀ q₀ : Bool}

open Xinghan.Ten (Face Edge sides)
open Xinghan.Flux (Surface)
variable {fs : List (Face V)}


open Xinghan.Shadow.Seat
open Xinghan.Kempe (Link Two Walk)

variable {θ : Bool}


open Crossing Ordered Xinghan.Joint.Stream
variable {S : List (V → Color)}

variable {i₀ : Bool} {L₀ R₀ : List V}

variable {δ : Bits G v x l c} {η : Bits G v x l c'} {ξ : Bits G v x l c''}
variable {run : StarRun P Q R j p₀ q₀}

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}

theorem Panel.mates.all_rows (mini : Surgery.minimum (cut G v) x fs)
    (fill : TriangleSpan (cut G v).edge) (t : P.tightRows) (out : P.outBC j)
    (small : P.narrowGates j σ) (g : P.mates j fs σ k U W)
    (τ : Bits G v x l c) (k' : Bool) : P.mates j fs τ k' U W := by
  obtain ⟨Z,h⟩ := g.1.has_mate mini t out τ k'
  have e : W = Z := by
    apply Classical.byContradiction
    intro neq
    rcases g.change mini t out h neq with r|r <;> exact r.unrestricted fill t out small
  exact e.symm ▸ h

theorem Panel.one_row (P : Panel G v x l f c) (mini : Surgery.minimum (cut G v) x fs)
    (fill : TriangleSpan (cut G v).edge) (t : P.tightRows) (out : P.outBC j)
    (small : P.narrowGates j σ) (m : P.edgePort j fs U) :
    P.fixedMate j fs U := by
  obtain ⟨W,h⟩ := m.has_mate mini t out σ false
  exact ⟨W,h.all_rows mini fill t out small⟩

theorem Panel.moves.wide_every (h : P.moves j fs U)
    (mini : Surgery.minimum (cut G v) x fs) (fill : TriangleSpan (cut G v).edge)
    (t : P.tightRows) (out : P.outBC j) (σ : Bits G v x l c) :
    ∃ a b z, P.gateJ j a ∧ P.gateJ j b ∧ P.gateJ j z ∧ a ≠ b ∧ z ≠ a ∧ z ≠ b ∧
      P.start σ a = P.start σ b ∧ P.start σ a = P.start σ z := by
  apply Classical.byContradiction
  intro n
  apply h.2
  apply P.one_row (σ := σ) mini fill t out _ h.1
  intro a b z p q r f g
  apply Classical.byContradiction
  intro o
  exact n ⟨a,b,z,p,q,r,(not_or.mp o).1,(not_or.mp (not_or.mp o).2).1,
    (not_or.mp (not_or.mp o).2).2,f,g⟩
end Xinghan.Joint
