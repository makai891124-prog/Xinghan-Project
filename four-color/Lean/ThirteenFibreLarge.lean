import ThirteenFibreArms

/-! 给定原图的五步去向位，在每张最短面表上都能找到该位的可见三点和至少十四个触面。 -/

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

def Panel.largeOn (P : Panel G v x l f c) (j : K G v x l c) (fs : List (Face V)) :=
  P.groupBC j ∧ 14 ≤ (P.star j fs).length ∧
  (∃ u, Seen fs u ∧ P.onBit j u) ∧
  ∀ u, Seen fs u → P.onBit j u → P.seenArms j fs u

theorem Trio.large_on (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (q : Surgery.minimum (cut G v) x fs) (t : P.tenFork Q R)
    (m : P.byBit Q j p₀) : P.largeOn j fs := by
  obtain ⟨s,r⟩ := roster_exists fs
  have y := h.focus_disc bad q r c t
  obtain ⟨j₁,b,d,g,out,_,spec,arms,u,_,beat,_⟩ := y.ext.2.2.2
  have n : (P.focused q r c).byBit (Q.focused q r c) j₁ b := fun σ => (spec σ).1
  have k := fun {i} => h.focus_control (a := i) (q := q) (r := r) bad m n
  obtain ⟨v₁,w⟩ := k.mp beat.1.1
  have lo := y.2 _ _ _ g
  rw [h.focus_star (q := q) (r := r) bad m n] at lo
  refine ⟨?_,lo,⟨u,v₁,w⟩,fun i a l =>
    h.focus_arms (q := q) (r := r) bad m n (arms _ (k.mpr ⟨a,l⟩))⟩
  have bc := Panel.focus_bc (P := P) q r v₁ (out _ beat.1.1).1
  intro i on
  apply P.frame_bc.mpr
  apply Classical.byContradiction
  intro e
  exact P.frame_ad.mp ((P.tag_group on w).mp (P.frame_ad.mpr e)) (P.frame_bc.mp bc)

end Xinghan.Joint
