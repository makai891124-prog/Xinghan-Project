import ThirteenBoundarySum

/-! 若两端都接触同一对外部块，且这对块不再接触第三个控制点，净次数逐值反号。 -/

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

open Xinghan.Joint.Shore Pulse

abbrev Panel.reaches (P : Panel G v x l f c) (j : K G v x l c)
    (σ : Bits G v x l c) (k : Bool) :=
  both (joinedGraph G v x) (P.onBit j) (P.axis σ k)

theorem Panel.reach_at (P : Panel G v x l f c) (on : P.onBit j u)
    (m : ¬P.onBit j a) (n : ¬P.onBit j b) (σ : Bits G v x l c) (k : Bool)
    (ua : (cut G v).edge u a) (ub : (cut G v).edge u b) : P.reaches j σ k a b u :=
  both.of_edges on (.inl ua) (.inl ub) (region.self _ _ m) (region.self _ _ n)

theorem Panel.far_value (P : Panel G v x l f c) (surf : Surface (cut G v).edge x fs)
    (t : P.tightRows) (out : P.outBC j) (on : P.onBit j u)
    (m : ¬P.onBit j a) (n : ¬P.onBit j b)
    (ua : (cut G v).edge u a) (ub : (cut G v).edge u b)
    (other : P.onBit j z) (ne : u ≠ z)
    (zd : (cut G v).edge z d) (ze : (cut G v).edge z e)
    {k : Bool} (p : P.bank j σ k a d) (q : P.bank j σ k b e)
    (stop : ∀ w, P.reaches j σ k a b w → u ≠ w → z = w) :
    flow (linkTable fs z) d e = -flow (linkTable fs u) a b := by
  have turn := P.other_flux surf t out on ua ub m n σ k
  have sub : ∀ i j, (cut G v).edge i j → (joinedGraph G v x).edge i j := fun _ _ h => .inl h
  have r := twin_total surf sub ne stop
  change flux _ (P.bank j σ k a) (P.bank j σ k b) = _ at r
  rw [r] at turn
  rw [←P.point_flux surf t out other zd ze (region.miss p) (region.miss q) σ k]
  unfold bank
  rw [←region.reroot p,←region.reroot q]
  exact turn

end Xinghan.Joint
