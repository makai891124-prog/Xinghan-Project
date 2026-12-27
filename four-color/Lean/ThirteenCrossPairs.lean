import ThirteenCrossMatch

/-! 同一条控制边上三套配对。一次性覆盖所有同色外邻点，公共邻点只能配到自身。 -/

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

theorem Panel.three_matchings (P : Panel G v x l f c) (t : P.tightRows)
    (e : (cut G v).edge u z) (k : P.onlyEdge σ τ u z) :
    P.outerPair σ u z B A ∧ P.outerPair σ u z B D ∧ P.outerPair σ z u C D := by
  obtain ⟨b,d,c',a,h⟩ := k
  have p := has_palette P.chart P.pair
  have n : P.start σ z ≠ f B := fun e => p.bc (e.symm.trans d)
  have m : P.start σ u ≠ f C := fun e => p.bc (b.symm.trans e)
  have ba := p.apart.symm
  have bd : (f B).1 ≠ (f D).1 := fun e => ba (e.trans p.rest.symm)
  have cd : (f C).1 ≠ (f D).1 := fun e => bd (P.pair.trans e)
  refine ⟨P.match_rows t (r₀ := x q) e b a n ba h ?_,
    P.match_rows t (r₀ := x q) e b a n bd h (fun ξ => (t.2 ξ).1.bd),
    P.match_rows t (r₀ := x s) ((cut G v).symm e) d c' m cd ?_ ?_⟩
  · intro ξ
    rw [reverse_two]
    exact (t.2 ξ).1.ab
  · intro i
    rw [h,or_comm]
  intro ξ
  rw [reverse_two]
  exact (t.2 ξ).1.dc

theorem Panel.common_fixed (P : Panel G v x l f c) (t : P.tightRows)
    (e : (cut G v).edge u z) (k : P.onlyEdge σ τ u z)
    {L : Ink} (ad : L = A ∨ L = D)
    (left : P.outerSpoke σ u L a) (right : P.outerSpoke σ z L a)
    (b₀ : P.outerSpoke σ z L b) (p : Walk (cut G v).edge (P.offEdge σ u z B L) a b) :
    b = a := by
  obtain ⟨l,r,_⟩ := P.three_matchings t e k
  rcases ad with rfl|rfl
  · exact pairs.fixed l left right b₀ p
  exact pairs.fixed r left right b₀ p

end Xinghan.Joint
