import ThirteenFibreOriginal

/-! 直接出口只需要最短表上的两个可见点或十三个触面，或原图整个控制分量至多两点。 -/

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

theorem Panel.persistentBC.not_few (m : P.persistentBC Q R fs)
    {ts : List (Face V)} (q : Surgery.minimum (cut G v) x ts) (k : P.fewSeen ts) : False := by
  obtain ⟨_,_,_,_,a,j,b,d,_,_,_,out,flip,_,_,_,_,_,_,g,_⟩ := m.1
  have c := m.2 ts q j b d g
  exact (k _ out flip).elim (Nat.not_lt_of_ge c.2.1) c.three

theorem Trio.few_double (h : Trio P Q R) (q : Surgery.minimum (cut G v) x fs)
    (a : P.fewSeen fs) (b : Q.fewSeen fs) (d : R.fewSeen fs) : DoubleUse G v := by
  apply Classical.byContradiction
  intro bad
  rcases h.three_persistent bad q.1 with k|k|k
  · exact k.not_few q a
  · exact k.not_few q b
  exact k.not_few q d

theorem Panel.smallBC.few (m : P.smallBC) (fs : List (Face V)) : P.fewSeen fs := by
  intro j t f
  obtain ⟨a,b,p⟩ := m _ t f
  exact .inr ⟨a,b,fun _ _ => p _⟩

theorem Trio.small_surface (h : Trio P Q R) (surf : Surface (cut G v).edge x fs)
    (a : P.smallBC) (b : Q.smallBC) (d : R.smallBC) : DoubleUse G v := by
  obtain ⟨_,q⟩ := minimize surf
  exact h.few_double q (a.few _) (b.few _) (d.few _)

end Xinghan.Joint
