import ThirteenHexagonPair

/-! 把六圈上的局部等价式直接写成真实外部连通块的判断。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface Support Linkage Visible Hexagon

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}


theorem Panel.current.paired (P : Panel G v x l f c)
    (mini : Surgery.minimum (cut G v) x fs) (t : P.tightRows) (out : P.outBC j)
    (σ : Bits G v x l c) (k : Bool) :
    Hexagon.paired (Interface.trace fs (P.onBit j)) (P.bank j σ k) where
  refl := fun {_} g => region.self _ _ (Panel.liveGate.gate g mini out).1.1
  symm := fun p => region.symm p
  trans := fun p m => region.trans p m
  separate := fun p h => Panel.current.colored mini out σ k (Int.ne_of_gt p) h.ends.2.symm
  unique := fun p r s z => Panel.current.single mini t out p r s z
  reply := fun p => Panel.current.partner mini t out p σ k

theorem Panel.ring_rule (P : Panel G v x l f c)
    (mini : Surgery.minimum (cut G v) x fs) (t : P.tightRows) (out : P.outBC j)
    (σ : Bits G v x l c) (k : Bool) (h : P.activeSix j fs σ)
    (small : Hexagon.small (Interface.trace fs (P.onBit j)))
    (w : Hexagon.ring (Interface.trace fs (P.onBit j)) a b d e z u) :
    P.bank j σ k a d ↔ ¬P.bank j σ k b e ∧ ¬P.bank j σ k u b :=
  (Panel.current.paired P mini t out σ k).neighbor_pair w (h.net k mini out small)

end Xinghan.Joint
