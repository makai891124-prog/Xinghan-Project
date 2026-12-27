import ThirteenFibreLarge

/-! 原图控制位不能属于 AD。以任意一张最短表认出它，再把四相读数和两个小块的交换送回原图。 -/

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

theorem Trio.control_original (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (surf : Surface (cut G v).edge x fs)
    (t : P.starFork Q R fs) : P.onlyBC Q R fs := by
  obtain ⟨ts,q⟩ := minimize surf
  have s := t
  obtain ⟨fork,a,j,b,d,m,on,ret,spec,ad|⟨out,ne,cx,run,y⟩⟩ := t
  · have e := h.large_on bad q fork (j := j) (p₀ := b) (fun σ => (spec σ).1)
    exact (P.frame_ad.mp ad.1 (P.frame_bc.mp (e.1 _ on))).elim
  have bc := (out _ on).1
  have flip := P.flip_of_bc ret bc
  have z := h.phase_advance s flip on bc
  have clock : P.fourClock := ⟨j,a,m,on,bc,flip,z,fun _ t _ => P.four_divides bad z t⟩
  refine ⟨fork,clock,?_,?_,a,j,b,d,m,on,ret,out,flip,ne,spec,cx,
    P.star_even out surf,y.2.1,?_,run,y⟩
  · intro η
    obtain ⟨ζ,_,e⟩ := run.next_Q η
    rw [e]
    exact R.start_mem ζ
  · intro ζ
    obtain ⟨η,_,e⟩ := run.next_R ζ
    rw [e]
    exact Q.start_mem η
  exact run.fourteen (h.allCross bad (surface_rim surf) fork)
    (h.both_lost bad (surface_rim surf) fork) surf

end Xinghan.Joint
