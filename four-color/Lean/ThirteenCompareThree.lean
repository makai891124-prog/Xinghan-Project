import ThirteenCompareStar

/-! 先选定同一执行中的三个实点，再允许任意更换面表。每次读取仍是同一组实点。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface Support Linkage Visible Hexagon Split SmallControl BoundaryCore LiftWalk TableCore Eliminate Disc Observed FaceWeight Calibration Compare

variable {ts : List (Face V)}

def Panel.everywhere (_ : Panel G v x l f c) (u : V) :=
  ∀ ts, Surface (cut G v).edge x ts → Seen ts u

def Panel.sameThree (P : Panel G v x l f c) (j : K G v x l c) :=
  ∃ u z a, z ≠ u ∧ a ≠ u ∧ a ≠ z ∧
    P.onBit j u ∧ P.onBit j z ∧ P.onBit j a ∧
    (cut G v).edge u z ∧ ((cut G v).edge u a ∨ (cut G v).edge z a) ∧
    P.everywhere u ∧ P.everywhere z ∧ P.everywhere a

theorem Panel.largeOn.common (h : P.largeOn j fs)
    (q : Surgery.minimum (cut G v) x fs) : P.sameThree j := by
  obtain ⟨_,_,⟨u,g,k⟩,e⟩ := h
  obtain ⟨z,a,d,f,l,v₁,w,r,t,m,p⟩ := e u g k
  exact ⟨u,z,a,d,f,l,k,r,t,m,p,fun _ n => seen_min P.wheel q n g,
    fun _ n => seen_min P.wheel q n v₁,fun _ n => seen_min P.wheel q n w⟩

theorem Panel.persistentBC.all_tables (h : P.persistentBC Q R fs)
    (run : StarRun P Q R j p₀ q₀) (m : Surface (cut G v).edge x ts) :
    P.sameThree j ∧ P.witnessed j ts := by
  obtain ⟨l,q⟩ := minimize m
  have e := h.2 l q _ _ _ run
  exact ⟨e.common q,e.more run.out q m⟩

end Xinghan.Joint
