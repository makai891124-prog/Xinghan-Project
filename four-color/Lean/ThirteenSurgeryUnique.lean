import ThirteenSurgeryWall

/-! 改从中间接触点读出同一对外部连通块。三个点不能都承载非零整数。 -/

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

theorem Panel.counter.move (p : P.counter j σ k u a b z d e)
    (q : P.counter j σ k u a b w a' b') (zw : z ≠ w) :
    P.counter j σ k z d e w a' b' :=
  ⟨q.1,zw,q.2.2.1,q.2.2.2.1,region.trans (region.symm p.2.2.2.2.1) q.2.2.2.2.1,
    region.trans (region.symm p.2.2.2.2.2) q.2.2.2.2.2⟩

theorem Panel.active_unique (P : Panel G v x l f c)
    (mini : Surgery.minimum (cut G v) x fs) (out : P.outBC j) (on : P.onBit j u)
    (m : ¬P.onBit j a) (n : ¬P.onBit j b) (p : flow (linkTable fs u) a b ≠ 0)
    (one : P.counter j σ k u a b z d e) (q : flow (linkTable fs z) d e ≠ 0)
    (two : P.counter j σ k u a b w a' b') (r : flow (linkTable fs w) a' b' ≠ 0) :
    z = w := by
  apply Classical.byContradiction
  intro zw
  obtain ⟨ua,ub,_⟩ := real_corner mini.1 p
  rcases P.distinct_counters mini.1 out on m n p one two zw with t|t|t
  · exact P.no_middle mini out two.1 two.2.2.2.2.1.ends.1 two.2.2.2.2.2.ends.1 r
      (seen_net p) (seen_net q) (two.reverse on ua ub).reaches (two.move one (Ne.symm zw)).reaches
      two.2.1.symm (Ne.symm zw) one.2.1 t
  · exact P.no_middle mini out on m n p (seen_net q) (seen_net r) one.reaches two.reaches
      one.2.1 two.2.1 zw t
  exact P.no_middle mini out one.1 one.2.2.2.2.1.ends.1 one.2.2.2.2.2.ends.1 q
    (seen_net p) (seen_net r) (one.reverse on ua ub).reaches (one.move two zw).reaches
    one.2.1.symm zw two.2.1 t

theorem Panel.active_triple (P : Panel G v x l f c)
    (mini : Surgery.minimum (cut G v) x fs) (t : P.tightRows)
    (out : P.outBC j) (on : P.onBit j u)
    (m : ¬P.onBit j a) (n : ¬P.onBit j b) (p : flow (linkTable fs u) a b ≠ 0)
    (one : P.counter j σ k u a b z d e) (q : flow (linkTable fs z) d e ≠ 0)
    (two : P.counter j σ k u a b w a' b') (r : flow (linkTable fs w) a' b' ≠ 0) :
    z = w ∧ d = a' ∧ e = b' := by
  obtain rfl := P.active_unique mini out on m n p one q two r
  obtain ⟨on,_,f,g,l,h⟩ := one
  obtain ⟨_,_,f',g',l',h'⟩ := two
  exact ⟨rfl,P.bank_unique_at t out on f f' l l',P.bank_unique_at t out on g g' h h'⟩
end Xinghan.Joint
