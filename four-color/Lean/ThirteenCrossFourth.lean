import ThirteenCrossJoined

/-! 第四套配对在接合两根后成立，配对两端仍然都是真实邻点。 -/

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


open Crossing
variable {S : List (V → Color)}

def Panel.lastPair (P : Panel G v x l f c) (σ : Bits G v x l c) (u z : V) :=
  pairs (joinedGraph G v x) (P.offEdge σ u z A C)
    (P.outerSpoke σ u A) (P.outerSpoke σ z A)

theorem Panel.last_matching (P : Panel G v x l f c) (t : P.tightRows)
    (e : (cut G v).edge u z) (k : P.onlyEdge σ τ u z) :
    P.lastPair σ u z := by
  obtain ⟨a,_,o,_,n⟩ := P.joined_forest t σ
  obtain ⟨b,_,w,_,m⟩ := P.joined_forest t τ
  have temp := k
  obtain ⟨ub,zc,uc,zb,eq⟩ := temp
  have all := has_palette P.chart P.pair
  have ba := all.ab.symm
  have bc := all.bc
  have ca := all.ac.symm
  have diff : (f C).1 ≠ (f A).1 := fun h => all.apart ((P.pair.trans h).symm)
  have one (i) : P.offEdge σ u z A C i ↔ i ≠ z ∧ Two (P.start σ) (f C) (f A) i := by
    unfold offEdge Two
    grind only
  have two (i) : P.offEdge σ u z A C i ↔ i ≠ u ∧ Two (P.start τ) (f C) (f A) i := by
    have h := eq i
    unfold offEdge Two
    grind only
  have ex {i} (w : P.start σ i = f A) : P.offEdge σ u z A C i := by
    unfold offEdge Two
    grind only
  have same : P.outerSpoke σ u A = P.outerSpoke τ u A := by
    funext i
    have h := eq i
    unfold outerSpoke spokeAt
    exact propext (by grind only)
  have r := a.joined
  have r' := b.joined
  rw [reverse_two] at r r'
  obtain ⟨mu,mz⟩ := P.finite.2 _ _ e
  constructor
  · intro i h
    rw [← P.no_extra_spoke (P.only_reverse k)]
    exact unique_port o n r mz zc diff (P.finite.2 _ _ h.1).2 one (ex h.2)
  intro i h
  rw [same,← P.no_extra_spoke k]
  exact unique_port w m r' mu uc diff (P.finite.2 _ _ h.1).2 two (ex h.2)

end Xinghan.Joint
