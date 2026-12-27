import ThirteenSurgeryRim

/-! 去掉一张外邻面后，最小表上出现的其余控制点仍可互通，路径允许离开控制分量。 -/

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

open Xinghan.Joint.Shore Pulse Surgery

theorem Panel.around_triangle (P : Panel G v x l f c)
    (mini : Surgery.minimum (cut G v) x fs) (out : P.outBC j) (on : P.onBit j u)
    (m : ¬P.onBit j a) (n : ¬P.onBit j b) (k : flow (linkTable fs u) a b ≠ 0)
    (sz : Seen fs z) (sw : Seen fs w) (p : P.onBit j z) (q : P.onBit j w)
    (uz : u ≠ z) (uw : u ≠ w) :
    Walk (cut G v).edge (avoid3 a b u) z w := by
  obtain ⟨ua,ub,ab⟩ := real_corner mini.1 k
  let K := fun i => i = u ∨ i = a ∨ i = b
  have tri : ∀ i j, K i → K j → i ≠ j → (cut G v).edge i j := by
    have := (cut G v).symm ua
    have := (cut G v).symm ub
    have := (cut G v).symm ab
    unfold K
    grind only
  obtain ⟨aq,ar,as₀⟩ := P.avoid_middle out on ua
  obtain ⟨bq,br,bs⟩ := P.avoid_middle out on ub
  have y (i) : x i ≠ u := fun e => P.control_off j i (e.symm ▸ on)
  have f := rim_side P.wheel (T := K) (by unfold K; have := y .q; grind only)
    (by unfold K; have := y .r; grind only) (by unfold K; have := y .s; grind only)
  have g := mini.same_piece (rim_clean P.wheel) tri (show K u from .inl rfl) f sz sw
    (by unfold K; grind only) (by unfold K; grind only)
  exact Fixed.stay_inside g (fun i r => by have := r.ends; unfold K at this; unfold avoid3; grind only)

end Xinghan.Joint
