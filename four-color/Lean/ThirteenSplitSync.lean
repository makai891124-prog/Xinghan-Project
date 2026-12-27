import ThirteenSplitBinary

/-! 另一批三点的读数与第一批同时变化。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface Support Linkage Visible Hexagon Split

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}


theorem Panel.binaryRing.sync (h : P.binaryRing j fs a b d e z u)
    (mini : Surgery.minimum (cut G v) x fs) (t : P.tightRows) (o : P.outBC j)
    (six : ∀ σ, P.activeSix j fs σ)
    (small : Hexagon.small (Interface.trace fs (P.onBit j)))
    (σ : Bits G v x l c) (k : Bool) :
    ¬P.bank j σ k b e ∧ (P.bank j σ k e u ↔ P.bank j σ k a d) ∧
    (P.bank j σ k u b ↔ P.bank j σ k d z) := by
  have r := P.ring_rule mini t o σ k (six σ) small h.1.rotate
  have l := P.ring_rule mini t o σ k (six σ) small h.1.rotate.rotate.rotate
  have p := P.ring_rule mini t o σ k (six σ) small h.1.rotate.rotate.rotate.rotate.rotate
  have v := h.2.1 σ k
  have w := h.2.2.2.2 σ k
  grind only

theorem Panel.binaryRing.other (h : P.binaryRing j fs a b d e z u)
    (mini : Surgery.minimum (cut G v) x fs) (t : P.tightRows) (o : P.outBC j)
    (six : ∀ σ, P.activeSix j fs σ)
    (small : Hexagon.small (Interface.trace fs (P.onBit j))) :
    P.binaryTriple j e u b := by
  have m := h.sync mini t o six small
  obtain ⟨σ,k,p⟩ := h.2.2.1
  obtain ⟨τ,k',q⟩ := h.2.2.2.1
  refine ⟨fun i r => (m i r).1,⟨_,_,(m σ k).2.1.mpr p⟩,
    ⟨_,_,(m τ k').2.2.mpr q⟩,?_⟩
  intro i r
  rw [(m i r).2.1,(m i r).2.2]
  exact h.2.2.2.2 i r

theorem Panel.binaryRing.both (h : P.binaryRing j fs a b d e z u)
    (mini : Surgery.minimum (cut G v) x fs) (t : P.tightRows) (o : P.outBC j)
    (six : ∀ σ, P.activeSix j fs σ)
    (small : Hexagon.small (Interface.trace fs (P.onBit j))) :
    P.binaryRing j fs e z u a b d :=
  ⟨h.1.rotate.rotate.rotate,h.other mini t o six small⟩

end Xinghan.Joint
