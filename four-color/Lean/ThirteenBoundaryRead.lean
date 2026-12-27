import ThirteenBoundaryPoint

/-! 取一个控制点作切分，在每一对外部连通块之间读回该中心的一条实边。 -/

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

variable {k : Bool}

theorem Panel.read_bank (P : Panel G v x l f c) (t : P.tightRows) (out : P.outBC j)
    (on : P.onBit j u) (ua : (cut G v).edge u a) (m : ¬P.onBit j a)
    (σ : Bits G v x l c) (k : Bool) (ub : (cut G v).edge u b) :
    P.bank j σ k a b ↔ b = a :=
  ⟨fun h => (P.bank_unique t out on ua ub h).symm,
    fun g => g.symm ▸ region.self _ _ m⟩

theorem Panel.point_flux (P : Panel G v x l f c) (surf : Surface (cut G v).edge x fs)
    (t : P.tightRows) (out : P.outBC j) (on : P.onBit j u)
    (ua : (cut G v).edge u a) (ub : (cut G v).edge u b)
    (m : ¬P.onBit j a) (n : ¬P.onBit j b) (σ : Bits G v x l c) (k : Bool) :
    flux (belt fs (P.onBit j) (fun d => d = u)) (P.bank j σ k a) (P.bank j σ k b) =
      flow (linkTable fs u) a b := by
  apply Eq.trans _ (point_flow fs on m n)
  apply isolate_pair
  intro d e p
  obtain ⟨_,h₁,_,rfl,_⟩ := mem_belt.mp p
  obtain ⟨ud,_,eu⟩ := edges_of_cyclic surf h₁
  have ue := (cut G v).symm eu
  exact ⟨P.read_bank t out on ua m σ k ud,P.read_bank t out on ub n σ k ud,
    P.read_bank t out on ua m σ k ue,P.read_bank t out on ub n σ k ue⟩

theorem Panel.other_flux (P : Panel G v x l f c) (surf : Surface (cut G v).edge x fs)
    (t : P.tightRows) (out : P.outBC j) (on : P.onBit j u)
    (ua : (cut G v).edge u a) (ub : (cut G v).edge u b)
    (m : ¬P.onBit j a) (n : ¬P.onBit j b) (σ : Bits G v x l c) (k : Bool) :
    flux (belt fs (P.onBit j) (fun d => d ≠ u)) (P.bank j σ k a) (P.bank j σ k b) =
      -flow (linkTable fs u) a b := by
  have eq := P.outer_balance surf j σ k (fun d => d = u) a b
  rw [P.point_flux surf t out on ua ub m n] at eq
  change _ + flux (belt fs (P.onBit j) (fun d => d ≠ u)) _ _ = _ at eq
  omega

end Xinghan.Joint
