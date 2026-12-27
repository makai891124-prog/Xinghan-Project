import ThirteenObservedOnto

/-! 若所有合法实现只有两种可见分组，不论表外还有多少种变化，都有双重复用。 -/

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


def visibleTwo (P : Panel G v x l f c) (fs : List (Face V)) :=
  ∃ m n : V → Bool, ∀ d, P.legal d →
    (∀ i, Seen fs i → mask d i = m i) ∨ (∀ i, Seen fs i → mask d i = n i)

theorem Panel.visible_double (P : Panel G v x l f c)
    (q : Surgery.minimum (cut G v) x fs) (m : visibleTwo P fs) : DoubleUse G v := by
  obtain ⟨s,r⟩ := roster_exists fs
  let F := P.focused q r c
  obtain ⟨k,t,u⟩ := m
  let cap := fun v₀ : V → Bool => fun i => if Seen fs i then v₀ i else mask c i
  have sync {d : V → Color} {k : V → Bool} (e : ∀ i, Seen fs i → mask d i = k i) :
      mask (seenColor fs c d) = cap k := by
    funext i
    by_cases g : Seen fs i
    · simpa only [mask,cap,focus_at g,ite_eq_left g] using e i g
    simp [cap,mask,seenColor,g]
  have two : TwoMasks (cut (reduced G v fs) v).edge (lanePin x s) (seenColor fs c c)
      (cap k) (cap t) := by
    intro d ok same
    obtain ⟨e,h,w⟩ := P.focus_onto q r (b₀ := c) (d₀ := d) ⟨ok,same⟩
    rw [←w]
    exact (u _ h).imp sync sync
  have T : Setup (reduced G v fs) v x s f (seenColor fs c c) :=
    ⟨F.wheel,F.finite,F.proper,F.chart,F.pair,_,_,two⟩
  exact (double_exact P.wheel q P.finite P.proper).mpr (T.two_masks_double (reduced_min P.wheel q).1)

end Xinghan.Joint
