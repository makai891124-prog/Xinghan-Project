import ThirteenFibreClock

/-! 三块反设在原图上的必要条件。每张最短表和每个实现同一来回的运行都必须保留同一位的三点与十四面。 -/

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

def Panel.persistentBC (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (R : Panel G v x l f c'') (fs : List (Face V)) :=
  P.onlyBC Q R fs ∧
  ∀ ts, Surgery.minimum (cut G v) x ts →
    ∀ j b d, StarRun P Q R j b d → P.largeOn j ts

theorem Trio.persistent (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (surf : Surface (cut G v).edge x fs)
    (t : P.starFork Q R fs) : P.persistentBC Q R fs :=
  ⟨h.control_original bad surf t,fun _ q _ _ _ run =>
    h.large_on bad q t.1 (run.by_bit h)⟩

theorem Trio.three_persistent (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (surf : Surface (cut G v).edge x fs) :
    P.persistentBC Q R fs ∨ Q.persistentBC R P fs ∨ R.persistentBC P Q fs :=
  (h.three_stars bad surf).imp (h.persistent bad surf)
    (Or.imp (h.rot.persistent bad surf) (h.rot.rot.persistent bad surf))

def Panel.fewSeen (P : Panel G v x l f c) (fs : List (Face V)) :=
  ∀ j, P.outBC j → P.allFlip j → (P.star j fs).length < 14 ∨
    ∃ a b, ∀ i, Seen fs i → P.onBit j i → i = a ∨ i = b

theorem Panel.largeOn.three (m : P.largeOn j fs)
    (t : ∃ a b, ∀ i, Seen fs i → P.onBit j i → i = a ∨ i = b) : False := by
  obtain ⟨a,b,e⟩ := t
  obtain ⟨_,_,⟨u,k,g⟩,l⟩ := m
  obtain ⟨z,d,n,p,x,y,w,h,r,_⟩ := l u k g
  have c := e u k g
  have m := e z y h
  have f := e d w r
  grind only

end Xinghan.Joint
