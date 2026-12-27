import ThirteenInterfaceSeat

/-! 从颜色改变的端点绕开控制分量可达的 AD 点全部自由。 -/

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

theorem Panel.same_pinned (P : Panel G v x l f c)
    (m : tag (cut G v).edge (lanePin x l) c a = none) (σ τ : Bits G v x l c) :
    P.start σ a = P.start τ a := by simp [start,realize,m,BitFiber.read]

theorem Panel.nearJ.outer_free (m : P.nearJ j a)
    (fill : TriangleSpan (cut G v).edge) (t : P.tightRows)
    (n : ¬P.allFreeNear j) (diff : P.start σ a ≠ P.start τ a)
    (path : P.exterior j a b) : tag (cut G v).edge (lanePin x l) c b ≠ none := by
  intro pin
  unfold allFreeNear at n
  obtain ⟨d,r⟩ := not_forall.mp n
  obtain ⟨g,w⟩ := Classical.not_imp.mp r
  have q := P.pin_to_p (path.mem t m.member) pin j
  have f := P.pin_to_p g.member (not_not.mp w) j
  have e := m.same_group g fill (Walk.append path (Walk.append (Reduction.reverse_walk q) f))
  exact diff (P.same_reach (Reduction.reverse_walk e) (P.same_pinned (not_not.mp w) σ τ))

theorem Panel.reversed_pair (P : Panel G v x l f c)
    (free : tag (cut G v).edge (lanePin x l) c a ≠ none) (τ : Bits G v x l c)
    (k : Bool) : P.axis (P.reverseAD τ) (!k) a = !(P.axis τ k a) := by
  by_cases z : mask c a = (f B).1
  · have h := P.reverse_bc τ z
    have v := P.bc_two z τ
    cases k <;> rcases v with p|p
    · rw [P.axis_inner τ false false p,P.axis_inner _ (!false) true (h.trans p)]; rfl
    · rw [P.axis_inner τ false true p,P.axis_inner _ (!false) false (h.trans p)]; rfl
    · rw [P.axis_inner τ true true p,P.axis_inner _ (!true) false (h.trans p)]; rfl
    rw [P.axis_inner τ true false p,P.axis_inner _ (!true) true (h.trans p)]; rfl
  have f := P.reversed τ z free
  rcases P.ad_two z τ with r|r <;> rcases P.ad_two z (P.reverseAD τ) with t|t
  · exact (f (r.trans t.symm)).elim
  · rw [P.axis_outer τ k false r,P.axis_outer _ (!k) true t]; rfl
  · rw [P.axis_outer τ k true r,P.axis_outer _ (!k) false t]; rfl
  exact (f (r.trans t.symm)).elim
end Xinghan.Joint
