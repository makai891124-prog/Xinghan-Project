import ThirteenInterfaceSide

/-! 改写外邻点的自由位后，每一条从指定点起步的外路仍在同一块中。 -/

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

theorem Panel.jump.keep (h : P.jump j σ τ k k' a b) (fill : TriangleSpan (cut G v).edge)
    (same : P.start σ a = P.start τ a) :
    P.jump j σ (P.copyNear j σ τ) k k' a b :=
  ⟨h.1,h.2.1,h.2.2.1,fun r => h.2.2.2 ((P.copy_bank fill h.1 same).mp r)⟩

theorem Panel.edgePort.same_end (p : P.edgePort j fs U) (out : P.outBC j)
    (surf : Surface (cut G v).edge x fs) (same : P.start σ U.2.1 = P.start τ U.2.1) :
    P.start σ U.2.2 = P.start τ U.2.2 := by
  obtain ⟨a,b,d⟩ := read_cyclic surf p.2.2.2
  have h := P.frame_ad.mp ((P.adjacent_row out p.1 a).resolve_left p.2.1).1
  have g := P.frame_ad.mp ((P.adjacent_row out p.1 ((cut G v).symm d)).resolve_left p.2.2.1).1
  have e : mask c U.2.1 = mask c U.2.2 :=
    (Bool.eq_not_of_ne h).trans (Bool.eq_not_of_ne g).symm
  exact P.same_reach ((here _ _ _).step (.inl ⟨b,e⟩) trivial) same

theorem Panel.mates.single_read (mini : Surgery.minimum (cut G v) x fs)
    (fill : TriangleSpan (cut G v).edge) (t : P.tightRows) (out : P.outBC j)
    (small : P.narrowGates j σ) (g : P.mates j fs σ k U W)
    (same : P.start σ U.2.1 = P.start τ U.2.1) (k' : Bool) : P.mates j fs τ k' U W := by
  obtain ⟨a,b⟩ := g.1.near mini.1
  have r := g.stays mini t out small (P.copy_agrees j σ τ) k'
  exact g.rematch ((P.copy_bank fill a same).mp r.2.2.2.2.2.2.1)
    ((P.copy_bank fill b (g.1.same_end out mini.1 same)).mp r.2.2.2.2.2.2.2)
end Xinghan.Joint
