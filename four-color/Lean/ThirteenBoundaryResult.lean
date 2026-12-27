import ThirteenBoundaryExact

/-! 若有两个候选回应，它们在控制分量内的相对位置必受分隔约束。 -/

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

theorem Panel.counter.reverse (m : P.counter j σ k u a b z d e) (on : P.onBit j u)
    (ua : (cut G v).edge u a) (ub : (cut G v).edge u b) : P.counter j σ k z d e u a b :=
  ⟨on,m.2.1.symm,ua,ub,region.symm m.2.2.2.2.1,region.symm m.2.2.2.2.2⟩

theorem Panel.distinct_counters (P : Panel G v x l f c) (surf : Surface (cut G v).edge x fs)
    (out : P.outBC j) (on : P.onBit j u) (m : ¬P.onBit j a) (n : ¬P.onBit j b)
    (p : flow (linkTable fs u) a b ≠ 0)
    {a' b' : V} (one : P.counter j σ k u a b z d e) (two : P.counter j σ k u a b w a' b')
    (ne : z ≠ w) : separates (cut G v) (P.onBit j) u z w := by
  obtain ⟨ua,ub,ab⟩ := real_corner surf p
  exact P.reach_order ab (P.edge_split out on m n ua ub ab σ k)
    (P.reach_at on m n σ k ua ub) one.reaches two.reaches one.2.1 two.2.1 ne

theorem Panel.star_pair (P : Panel G v x l f c) (surf : Surface (cut G v).edge x fs)
    (out : P.outBC j) (on : P.onBit j u) (m : ¬P.onBit j a) (n : ¬P.onBit j b)
    (p : flow (linkTable fs u) a b ≠ 0)
    {a' b' : V} (one : P.counter j σ k u a b z d e) (two : P.counter j σ k u a b w a' b')
    (ne : z ≠ w) (uz : (cut G v).edge u z) (uw : (cut G v).edge u w) :
    ¬avoids (cut G v) (P.onBit j) z w u := by
  rcases P.distinct_counters surf out on m n p one two ne with h|h|h
  · exact (h (.step (.start ⟨on,two.2.1⟩) (.inl uz) ⟨one.1,ne⟩)).elim
  · exact h
  exact (h (.step (.start ⟨on,one.2.1⟩) (.inl uw) ⟨two.1,ne.symm⟩)).elim

end Xinghan.Joint
