import ThirteenSurgeryPair

/-! 一次选面，所有控制位、所有行和两套外部分组同时适用。两次配对回到同一组三点。 -/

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

variable {k : Bool} {a' b' : V}

theorem Panel.paired_back (P : Panel G v x l f c)
    (mini : Surgery.minimum (cut G v) x fs) (t : P.tightRows)
    (out : P.outBC j) (on : P.onBit j u)
    (p : flow (linkTable fs u) a b ≠ 0)
    (one : P.counter j σ k u a b z d e) (q : flow (linkTable fs z) d e ≠ 0)
    (two : P.counter j σ k z d e w a' b') (r : flow (linkTable fs w) a' b' ≠ 0) :
    u = w ∧ a = a' ∧ b = b' := by
  obtain ⟨ua,ub,_⟩ := real_corner mini.1 p
  exact P.active_triple mini t out one.1 one.2.2.2.2.1.ends.1 one.2.2.2.2.2.ends.1 q
    (one.reverse on ua ub) p two r

def Panel.pairedBC (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (R : Panel G v x l f c'') (fs : List (Face V)) :=
  P.extendedBC Q R fs ∧
  ∀ (j : K G v x l c), P.outBC j → ∀ u a b, P.onBit j u → ¬P.onBit j a → ¬P.onBit j b →
    flow (linkTable fs u) a b ≠ 0 → ∀ σ k, ∃ z d e, P.counter j σ k u a b z d e ∧
      flow (linkTable fs z) d e = -flow (linkTable fs u) a b ∧
      ∀ w a' b', P.counter j σ k u a b w a' b' → flow (linkTable fs w) a' b' ≠ 0 →
        z = w ∧ d = a' ∧ e = b'

theorem Panel.pair_all (h : P.extendedBC Q R fs)
    (mini : Surgery.minimum (cut G v) x fs) : P.pairedBC Q R fs :=
  ⟨h,fun _ out _ _ _ on m n p => P.paired mini h.2.1 out on m n p⟩

theorem Trio.three_paired (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (surf : Surface (cut G v).edge x fs) (fill : TriangleSpan (cut G v).edge) :
    ∃ ts, Surgery.minimum (cut G v) x ts ∧
      (P.pairedBC Q R ts ∨ Q.pairedBC R P ts ∨ R.pairedBC P Q ts) := by
  obtain ⟨ts,mini⟩ := minimize surf
  refine ⟨ts,mini,?_⟩
  rcases h.three_extended bad mini.1 fill with k|k|k
  · exact .inl (Panel.pair_all k mini)
  · exact .inr (.inl (Panel.pair_all k mini))
  exact .inr (.inr (Panel.pair_all k mini))
end Xinghan.Joint
