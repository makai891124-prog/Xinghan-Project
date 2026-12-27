import ThirteenBoundaryOrder

/-! 删去任意一点仍然连通的控制分量。指定外部块以后，回应的中心和两端点都唯一。 -/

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

def Panel.counter (P : Panel G v x l f c) (j : K G v x l c)
    (σ : Bits G v x l c) (k : Bool) (u a b z d e : V) :=
  P.onBit j z ∧ u ≠ z ∧ (cut G v).edge z d ∧ (cut G v).edge z e ∧
    P.bank j σ k a d ∧ P.bank j σ k b e

variable {k : Bool}

theorem Panel.counter.reaches (m : P.counter j σ k u a b z d e) : P.reaches j σ k a b z :=
  both.of_edges m.1 (.inl m.2.2.1) (.inl m.2.2.2.1) m.2.2.2.2.1 m.2.2.2.2.2

theorem Panel.one_counter (P : Panel G v x l f c) (intact : unbroken (cut G v) (P.onBit j))
    (e₀ : (cut G v).edge a b) (n : P.axis σ k a ≠ P.axis σ k b)
    (p : P.reaches j σ k a b u) (m : P.counter j σ k u a b z d e)
    (w : V) (q : P.reaches j σ k a b w) (t : u ≠ w) : z = w := by
  have safe : unbroken (joinedGraph G v x) (P.onBit j) :=
    fun _ _ _ g r s h y => lift_avoid (intact _ _ _ g r s h y)
  exact unbroken.unique P.joined_planar (.inl e₀) n safe p m.reaches q m.2.1 t

theorem Panel.same_counter (P : Panel G v x l f c) (t : P.tightRows) (out : P.outBC j)
    (m : P.counter j σ k u a b z d e)
    (all : ∀ w, P.reaches j σ k a b w → u ≠ w → z = w)
    {d' e' : V} (q : P.counter j σ k u a b w d' e') : z = w ∧ d = d' ∧ e = e' := by
  obtain rfl := all w q.reaches q.2.1
  obtain ⟨on,_,f,g,l,r⟩ := m
  obtain ⟨_,_,f',g',l',r'⟩ := q
  exact ⟨rfl,P.bank_unique_at t out on f f' l l',P.bank_unique_at t out on g g' r r'⟩

end Xinghan.Joint
