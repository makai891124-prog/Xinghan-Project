import ThirteenOrderLayer

/-! 单边翻转的四套配对共用相同的实际邻点与同一个平面子式。 -/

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

open Ordered
variable {i₀ : Bool} {L₀ R₀ : List V}

theorem Panel.paired_layer (P : Panel G v x l f c) (t : P.tightRows)
    (e : (cut G v).edge u z) (k : P.onlyEdge σ τ u z) (r i : Bool) :
    pairs (joinedGraph G v x) (P.layerAt σ u z r i) (P.mark σ u i) (P.mark σ z i) := by
  obtain ⟨ab,bd,cd⟩ := P.three_matchings t e k
  obtain ⟨a,b,d⟩ := P.away_layer σ u z
  cases r <;> cases i
  · exact add_pairs ab (.inr a)
  · have dc := add_pairs (x := x p) (y := x s)
      (show pairs _ _ _ _ from cd) (.inl b)
    exact ⟨dc.toLeft,dc.toRight⟩
  · exact P.last_matching t e k
  exact add_pairs bd (.inl d)

theorem Panel.outer_bands (P : Panel G v x l f c) (t : P.tightRows)
    (e : (cut G v).edge u z) (k : P.onlyEdge σ τ u z) (r : Bool) :
    Bands (joinedGraph G v x) u z (P.layerAt σ u z r) (P.mark σ u) (P.mark σ z) := by
  have edge (i) : G.edge v (x i) := (P.wheel.rim.2 _).mp (by cases i <;> simp)
  refine ⟨Reduction.planarMinor P.wheel.planar (tie_minor (edge p) (edge s)),.inl e,
    fun _ _ a => .inl a.1,fun _ _ b => .inl b.1,P.paired_layer t e k r,?_,fun i _ => P.layer_split r i⟩
  intro i a h
  cases r <;> cases i
  · exact ⟨h.1,h.2.1⟩
  · exact ⟨h.2.1,h.1⟩
  · exact ⟨h.1,h.2.1⟩
  exact ⟨h.1,h.2.1⟩

end Xinghan.Joint
