import ThirteenObservedFocus

/-! 把同一边界下的任一分组图限制到表内，颜色记号与五席坐标不变。 -/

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


theorem Panel.focused (P : Panel G v x l f c) (q : Surgery.minimum (cut G v) x fs)
    (r : roster fs s₁) (b₀ : V → Color) :
    Panel (reduced G v fs) v x s₁ f (seenColor fs b₀ c) := by
  have e : seenColor fs b₀ c ∘ x = c ∘ x :=
    funext fun _ => focus_at (see_seat P.wheel q.1 _) _ _
  exact ⟨TableCore.wheel P.wheel q.1,r.support _ _,focus_proper P.proper _ _,by rw [e]; exact P.chart,P.pair⟩

theorem Panel.focus_legal (P : Panel G v x l f c) (q : Surgery.minimum (cut G v) x fs)
    (r : roster fs s₁) (b₀ : V → Color) (h : P.legal d₀) :
    (P.focused q r b₀).legal (seenColor fs b₀ d₀) :=
  ⟨focus_proper h.1 _ _,focus_same r h.2 b₀⟩

theorem Panel.focus_bad (P : Panel G v x l f c) (q : Surgery.minimum (cut G v) x fs)
    (bad : ¬DoubleUse G v) : ¬DoubleUse (reduced G v fs) v :=
  fun h => bad ((double_exact P.wheel q P.finite P.proper).mpr h)

theorem Panel.focus_out (q : Surgery.minimum (cut G v) x fs) (r : roster fs s₁)
    (h : (P.focused q r b₀).legal d₀) (m : ¬Seen fs a) : d₀ a = b₀ a := by
  rw [h.2 _ (.inl (fun k => m ((r.2 _).mp k))),seenColor,ite_eq_right m]

end Xinghan.Joint
