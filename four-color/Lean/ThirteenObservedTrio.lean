import ThirteenObservedTwo

/-! 原图恰有三张分组图又无双重复用时，任意两张分组图都必须在表内分开。 -/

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


theorem Trio.visible_difference (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (q : Surgery.minimum (cut G v) x fs) : ∃ i, Seen fs i ∧ mask c i ≠ mask c' i := by
  apply Classical.byContradiction
  intro n
  apply bad (P.visible_double q ?_)
  refine ⟨mask c,mask c'',?_⟩
  intro d k
  rcases h.covers d k with e|e|e
  · exact .inl fun i _ => congrFun e i
  · exact .inl fun i m => (congrFun e i).trans
      (Classical.byContradiction fun a => n ⟨i,m,Ne.symm a⟩)
  exact .inr fun i _ => congrFun e i

theorem Trio.focus_left (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (q : Surgery.minimum (cut G v) x fs) (b₀ : V → Color) :
    mask (seenColor fs b₀ c) ≠ mask (seenColor fs b₀ c') := by
  obtain ⟨i,g,r⟩ := h.visible_difference bad q
  exact fun k => r ((focus_eq fs b₀).mp k i g)

theorem Trio.focused (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (q : Surgery.minimum (cut G v) x fs) (r : roster fs s₁) (b₀ : V → Color) :
    Trio (P.focused q r b₀) (Q.focused q r b₀) (R.focused q r b₀) where
  ab := focus_same r h.ab b₀
  ac := focus_same r h.ac b₀
  left := h.focus_left bad q b₀
  right := (h.rot.rot.focus_left bad q b₀).symm
  apart := h.rot.focus_left bad q b₀
  covers d k := by
    obtain ⟨a,t,l⟩ := P.focus_onto q r k
    rw [←l]
    rcases h.covers _ t with e|e|e
    · exact .inl ((focus_eq _ _).mpr fun _ _ => congrFun e _)
    · exact .inr (.inl ((focus_eq _ _).mpr fun _ _ => congrFun e _))
    exact .inr (.inr ((focus_eq _ _).mpr fun _ _ => congrFun e _))

end Xinghan.Joint
