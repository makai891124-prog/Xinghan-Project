import ThirteenFibreRow

/-! 三块反设下，可见点上的分组已经决定整张图所属的块，且每一块的投影都满。 -/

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

variable {σ₁ τ₁ : Bits (reduced G v fs) v x s₁ (seenColor fs b₀ c)}
variable {η₁ : Bits (reduced G v fs) v x s₁ (seenColor fs b₀ c')}
variable {j₁ : K (reduced G v fs) v x s₁ (seenColor fs b₀ c)}
variable {q : Surgery.minimum (cut G v) x fs} {r : roster fs s₁}

theorem Trio.focus_cell (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (q : Surgery.minimum (cut G v) x fs) (m : P.legal d₀)
    (k : ∀ a, Seen fs a → mask d₀ a = mask c a) : mask d₀ = mask c := by
  rcases h.covers _ m with t|t|t
  · exact t
  · obtain ⟨i,e,n⟩ := h.visible_difference bad q
    exact (n ((k i e).symm.trans (congrFun t i))).elim
  obtain ⟨i,e,n⟩ := h.rot.rot.visible_difference bad q
  exact (n ((congrFun t i).symm.trans (k i e))).elim

theorem Trio.row_onto (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (q : Surgery.minimum (cut G v) x fs) (r : roster fs s₁)
    (σ₁ : Bits (reduced G v fs) v x s₁ (seenColor fs b₀ c)) :
    ∃ σ, matchOn fs (P.start σ) ((P.focused q r b₀).start σ₁) := by
  let J := P.focused q r b₀
  obtain ⟨m,n⟩ := J.space_spec.mp (J.start_mem σ₁)
  obtain ⟨d,g,e⟩ := P.focus_onto q r m
  rw [←e] at n
  have a := h.focus_cell bad q g ((focus_eq _ _).mp n)
  obtain ⟨σ,rfl⟩ := P.space_code (P.space_spec.mpr ⟨g,a⟩)
  exact ⟨σ,e ▸ focus_match fs b₀ (P.start σ)⟩

theorem Panel.focus_unique (q : Surgery.minimum (cut G v) x fs) (r : roster fs s₁)
    (m : (P.focused q r b₀).legal d₀) (k : matchOn fs d₂ d₀) :
    seenColor fs b₀ d₂ = d₀ := by
  funext i
  by_cases w : Seen fs i
  · exact (focus_at w _ _).trans (k i w)
  exact (show seenColor fs b₀ d₂ i = b₀ i from ite_eq_right w).trans
    (Panel.focus_out (P := P) q r m w).symm

end Xinghan.Joint
