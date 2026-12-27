import ThirteenCompareThree

/-! 三块出口可对不同候选控制位选用不同的原始面表，既不要求表最短，也不要求表相同。 -/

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

def Panel.misses (P : Panel G v x l f c) :=
  ∀ j, P.outBC j → P.allFlip j →
    ¬P.sameThree j ∨ ∃ ts, Surface (cut G v).edge x ts ∧ (P.star j ts).length < 14

theorem Panel.fewSeen.misses (h : P.fewSeen fs) (m : Surface (cut G v).edge x fs) :
    P.misses := by
  intro j o k
  rcases h j o k with d|⟨u,z,e⟩
  · exact .inr ⟨_,m,d⟩
  left
  rintro ⟨x,y,w,p,q,r,l,s,t,_,_,a,b,c⟩
  have i := e x (a _ m) l
  have f := e y (b _ m) s
  have g := e w (c _ m) t
  grind only

theorem Panel.persistentBC.caught (h : P.persistentBC Q R fs)
    (m : Surface (cut G v).edge x fs) (n : P.misses) : False := by
  obtain ⟨_,_,_,_,a,j,b,d,_,_,_,out,flip,_,_,_,_,_,_,g,_⟩ := h.1
  rcases n _ out flip with e|⟨ts,p,k⟩
  · exact e (h.all_tables g m).1
  exact Nat.not_lt_of_ge (h.all_tables g p).2.1 k

theorem Trio.missing_double (h : Trio P Q R) (m : Surface (cut G v).edge x fs)
    (a : P.misses) (b : Q.misses) (d : R.misses) : DoubleUse G v := by
  apply Classical.byContradiction
  intro bad
  rcases h.three_persistent bad m with k|k|k
  · exact k.caught m a
  · exact k.caught m b
  exact k.caught m d

theorem Trio.few_original (h : Trio P Q R) (m : Surface (cut G v).edge x fs)
    (a : P.fewSeen fs) (b : Q.fewSeen fs) (d : R.fewSeen fs) : DoubleUse G v :=
  h.missing_double m (a.misses m) (b.misses m) (d.misses m)

end Xinghan.Joint
