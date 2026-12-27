import ThirteenObservedPanel

/-! 把表内的任意合法实现接回原图。支撑以外的名字也按原有约定固定。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface Support Linkage Visible Hexagon Split SmallControl BoundaryCore LiftWalk TableCore Eliminate Disc Observed

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}


variable {s₁ : List V} {b₀ d₀ d₂ : V → Color}


theorem Panel.focus_onto (P : Panel G v x l f c) (q : Surgery.minimum (cut G v) x fs)
    (r : roster fs s₁) (h : (P.focused q r b₀).legal d₀) :
    ∃ d, P.legal d ∧ seenColor fs b₀ d = d₀ := by
  let k := TableCore.extend (cut G v) fs c d₀
  let d := fun i => if i ∈ l then k i else c i
  have p := extend_proper P.wheel q P.finite P.proper h.1
  have same {i} (m : Seen fs i) : d i = d₀ i := by
    have u := (covered P.wheel q P.finite (r.support G v) m).1
    exact (ite_eq_left u).trans (keep_color _ _ _ m)
  refine ⟨d,⟨?_,?_⟩,?_⟩
  · intro i j e
    have a := P.finite.2 _ _ e
    unfold d
    rw [ite_eq_left a.1,ite_eq_left a.2]
    exact p _ _ e
  · rintro i (o|⟨i,rfl⟩)
    · exact ite_eq_right o
    have m := see_seat P.wheel q.1 i
    exact (same m).trans ((h.2 _ (.inr ⟨i,rfl⟩)).trans (focus_at m _ _))
  funext i
  by_cases m : Seen fs i
  · exact (focus_at m _ _).trans (same m)
  exact (show seenColor fs b₀ d i = b₀ i from ite_eq_right m).trans
    (Panel.focus_out (P := P) q r h m).symm

end Xinghan.Joint
