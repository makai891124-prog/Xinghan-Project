import ThirteenSurgeryResidue

/-! 允许任意多个入口和割点。对固定分组，每个非零出现位置有唯一、等量反向的非零回应。 -/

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

variable {k : Bool}

theorem Panel.active_value (P : Panel G v x l f c)
    (mini : Surgery.minimum (cut G v) x fs) (t : P.tightRows)
    (out : P.outBC j) (on : P.onBit j u)
    (m : ¬P.onBit j a) (n : ¬P.onBit j b) (p : flow (linkTable fs u) a b ≠ 0)
    (one : P.counter j σ k u a b z d e) (q : flow (linkTable fs z) d e ≠ 0) :
    flow (linkTable fs z) d e = -flow (linkTable fs u) a b := by
  have zero := P.zero_rest mini out on m n p one q
  have part := Shore.split_one fs (P.onBit j) (fun i => i ≠ u) z
    (between (P.bank j σ k a) (P.bank j σ k b)) one.2.1.symm
  obtain ⟨ua,ub,_⟩ := real_corner mini.1 p
  obtain ⟨other,_,zd,ze,r,s⟩ := one
  have turn := P.other_flux mini.1 t out on ua ub m n σ k
  unfold flux at turn zero
  rw [part,zero,Int.add_zero] at turn
  rw [←P.point_flux mini.1 t out other zd ze (region.miss r) (region.miss s) σ k]
  unfold bank
  rw [←region.reroot r,←region.reroot s]
  exact turn

theorem Panel.paired (P : Panel G v x l f c)
    (mini : Surgery.minimum (cut G v) x fs) (t : P.tightRows)
    (out : P.outBC j) (on : P.onBit j u)
    (m : ¬P.onBit j a) (n : ¬P.onBit j b)
    (p : flow (linkTable fs u) a b ≠ 0) (σ : Bits G v x l c) (k : Bool) :
    ∃ z d e, P.counter j σ k u a b z d e ∧
      flow (linkTable fs z) d e = -flow (linkTable fs u) a b ∧
      ∀ w a' b', P.counter j σ k u a b w a' b' → flow (linkTable fs w) a' b' ≠ 0 →
        z = w ∧ d = a' ∧ e = b' := by
  obtain ⟨z,d,e,one,sign⟩ := P.get_counter mini.1 t out on m n p σ k
  have q : flow (linkTable fs z) d e ≠ 0 := by omega
  exact ⟨z,d,e,one,P.active_value mini t out on m n p one q,
    fun _ _ _ two r => P.active_triple mini t out on m n p one q two r⟩
end Xinghan.Joint
