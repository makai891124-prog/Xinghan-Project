import ThirteenCoreDistinct

/-! 把整数回应定位到唯一反向排列的实际三角面。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core

variable {k : Bool} {a' b' : V}

theorem Panel.face_pair (P : Panel G v x l f c)
    (mini : Surgery.minimum (cut G v) x fs) (t : P.tightRows) (out : P.outBC j)
    (on : P.onBit j u) (m : ¬P.onBit j a) (n : ¬P.onBit j b)
    (p : CyclicFace fs u a b) (σ : Bits G v x l c) (k : Bool) :
    ∃ z d e, P.counter j σ k u a b z d e ∧ CyclicFace fs z e d ∧
      ∀ w a' b', P.counter j σ k u a b w a' b' → registered fs w a' b' →
        z = w ∧ d = a' ∧ e = b' := by
  have q := (read_positive P.wheel mini).mp p
  obtain ⟨z,d,e,h,g,r⟩ := P.paired mini t out on m n (Int.ne_of_gt q) σ k
  have y := flow_skew (linkTable fs z) e d
  exact ⟨z,d,e,h,(read_positive P.wheel mini).mpr (by omega),
    fun _ _ _ v h => r _ _ _ v ((read_nonzero P.wheel mini).mp h)⟩

theorem Panel.face_shared (P : Panel G v x l f c)
    (mini : Surgery.minimum (cut G v) x fs) (t : P.tightRows) (out : P.outBC j)
    (on : P.onBit j u) (m : ¬P.onBit j a) (n : ¬P.onBit j b)
    (p : CyclicFace fs u a b) (y : P.onBit j z) (uz : u ≠ z) (f₀ : Seen fs z)
    (za : (cut G v).edge z a) (zb : (cut G v).edge z b) :
    CyclicFace fs z b a ∧ ∀ σ k, P.counter j σ k u a b z a b ∧
      ∀ w a' b', P.counter j σ k u a b w a' b' → registered fs w a' b' →
        z = w ∧ a = a' ∧ b = b' := by
  have r := second_seen P.wheel mini p ⟨(cut G v).symm za,(cut G v).symm zb,f₀⟩ uz
  refine ⟨r,?_⟩
  intro σ k
  have h : P.counter j σ k u a b z a b := ⟨y,uz,za,zb,region.self _ _ m,region.self _ _ n⟩
  exact ⟨h,fun _ _ _ g v => P.active_triple mini t out on m n
    ((read_nonzero P.wheel mini).mp (.inl p)) h ((read_nonzero P.wheel mini).mp (.inr r))
    g ((read_nonzero P.wheel mini).mp v)⟩
end Xinghan.Joint
