import ThirteenBoundarySplit

/-! 任一非零净次数在任意一行的两种外部二分下，都有另一个控制点和一条实边反号回应。 -/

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

theorem Panel.bit_inside (P : Panel G v x l f c) (on : P.onBit j u) : u ∈ l := by
  apply laneSupport x l
  intro pin
  unfold onBit at on
  rw [tag_pin _ _ pin] at on
  cases on

theorem Panel.pick_outer (P : Panel G v x l f c) (fs : List (Face V)) {k : Bool}
    (m : flux (belt fs (P.onBit j) (fun i => i ≠ u)) (P.bank j σ k a) (P.bank j σ k b) < 0) :
    ∃ z d e, P.onBit j z ∧ z ≠ u ∧ P.bank j σ k a d ∧ P.bank j σ k b e ∧
      flow (linkTable fs z) d e < 0 := by
  obtain ⟨d,e,p,q,n⟩ := take_neg m
  unfold flow at n
  obtain ⟨z,h,t,g⟩ := pick_point l (fun _ on _ => P.bit_inside on) n
  exact ⟨z,d,e,h,t,p,q,(point_flow fs h p.ends.1 q.ends.1) ▸ g⟩

theorem Panel.bank_reply (P : Panel G v x l f c) (surf : Surface (cut G v).edge x fs)
    (t : P.tightRows) (out : P.outBC j) (on : P.onBit j u)
    (m : ¬P.onBit j a) (n : ¬P.onBit j b) (pos : 0 < flow (linkTable fs u) a b)
    (σ : Bits G v x l c) (k : Bool) :
    ∃ z d e, P.onBit j z ∧ z ≠ u ∧ P.bank j σ k a d ∧ P.bank j σ k b e ∧
      flow (linkTable fs z) d e < 0 := by
  obtain ⟨ua,_,bu⟩ := edges_of_cyclic surf (mem_table.mp (positive_mem pos))
  apply P.pick_outer fs
  rw [P.other_flux surf t out on ua ((cut G v).symm bu) m n]
  omega

end Xinghan.Joint
