import ThirteenStreamActual

/-! 由面表和单边条件直接实现流量与配对的全部假设。 -/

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

theorem StarRun.Sole.shore_edges (h : run.Sole u z)
    (surf : Surface (cut G v).edge x fs) (σ : Bits G v x l c) :
    localEdges (joinedGraph G v x) (P.mark σ u) (shore fs u z) := by
  intro a b r
  obtain ⟨ua,ub,ab,m,n⟩ := counted_edge surf r
  have d := (valid (pin := lanePin x l) P.proper σ).1 _ _ ab
  refine ⟨.inl ab,?_⟩
  rcases h.ink ua m σ with p|p
  · exact ⟨false,⟨ua,p⟩,ub,(h.ink ub n σ).resolve_left (fun e => d (p.trans e.symm))⟩
  exact ⟨true,⟨ua,p⟩,ub,(h.ink ub n σ).resolve_right (fun e => d (p.trans e.symm))⟩

theorem StarRun.Sole.stream (h : run.Sole u z) (surf : Surface (cut G v).edge x fs)
    (t : P.tightRows) (k : P.onlyEdge σ τ u z) (r : Bool) :
    Traffic (joinedGraph G v x) u z (P.layerAt σ u z r) (P.mark σ u) (P.mark σ z)
      (shore fs u z) (shore fs z u) :=
  ⟨P.outer_bands t h.edge k r,h.shore_edges surf σ,h.swap.shore_edges surf σ,
    shore_cancel surf h.interior h.swap.interior,h.only_common surf σ,h.swap.only_common surf σ⟩

theorem StarRun.Sole.opposite (h : run.Sole u z) (surf : Surface (cut G v).edge x fs)
    (t : P.tightRows) (k : P.onlyEdge σ τ u z) (r : Bool)
    (m : active (shore fs u z) a b) :
    ∃ d e, Together (joinedGraph G v x) (P.layerAt σ u z r) (P.mark σ u) (P.mark σ z) a d ∧
      Together (joinedGraph G v x) (P.layerAt σ u z r) (P.mark σ u) (P.mark σ z) b e ∧
      flow (shore fs z u) d e = -flow (shore fs u z) a b := by
  have f := h.stream surf t k r
  apply f.pass m
  intro i j k l s a b p q _ _
  exact f.bands.align_shared (p.strip f a) (q.strip f.swap b)

end Xinghan.Joint
