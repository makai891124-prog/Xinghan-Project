import ThirteenSplitTriad

/-! 三对若分别都能接通，就在每一行、每一种分组下同时接通。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface Support Linkage Visible Hexagon Split

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}


theorem Panel.triadSet.all (h : P.triadSet j fs a b z)
    (mini : Surgery.minimum (cut G v) x fs) (fill : TriangleSpan (cut G v).edge)
    (t : P.tightRows) (o : P.outBC j)
    (p : P.openPair j a b) (q : P.openPair j b z) (r : P.openPair j z a)
    (σ : Bits G v x l c) (k : Bool) : P.bank j σ k a b := by
  obtain ⟨i,m⟩ := h σ
  have x := (m a).mpr (.inl rfl)
  have y := (m b).mpr (.inr (.inl rfl))
  apply x.stays y mini fill t o _ σ k
  intro u w s d n
  have := (m u).mp s
  have := (m w).mp d
  have p₁ := p.not_barred
  have p₂ := p.symm.not_barred
  have q₁ := q.not_barred
  have q₂ := q.symm.not_barred
  have r₁ := r.not_barred
  have r₂ := r.symm.not_barred
  grind only

theorem Panel.triadSet.rot (h : P.triadSet j fs a b z) : P.triadSet j fs b z a := by
  intro σ
  obtain ⟨i,p⟩ := h σ
  refine ⟨i,fun x => ?_⟩
  rw [p]
  grind only

theorem Panel.triadSet.two_options (h : P.triadSet j fs a b z)
    (mini : Surgery.minimum (cut G v) x fs) (fill : TriangleSpan (cut G v).edge)
    (t : P.tightRows) (o : P.outBC j) (ab : a ≠ b)
    (p : P.openPair j a b) (lost : ¬P.bank j τ k' a b) :
    (P.barred j z a ∧ P.openPair j b z ∧
      ∀ σ k, P.bank j σ k a b ↔ ¬P.bank j σ k b z) ∨
    (P.barred j b z ∧ P.openPair j z a ∧
      ∀ σ k, P.bank j σ k a b ↔ ¬P.bank j σ k z a) := by
  have e := h.any mini fill t o ab p
  rcases (e τ k').resolve_left lost with q|r
  · have g : P.openPair j b z := ⟨τ,k',q⟩
    have f := P.closed_pair (a := z) (b := a) (j := j)
      (fun w => lost (h.all mini fill t o p g w τ k'))
    exact .inl ⟨f,g,fun σ k =>
      ⟨fun u v => f.symm σ k (region.trans u v),fun n =>
        (e σ k).resolve_right (fun m => f σ k (m.resolve_left n))⟩⟩
  have g : P.openPair j z a := ⟨τ,k',r⟩
  have f := P.closed_pair (a := b) (b := z) (j := j)
    (fun w => lost (h.all mini fill t o p w g τ k'))
  exact .inr ⟨f,g,fun σ k =>
    ⟨fun u v => f.symm σ k (region.trans v u),fun n =>
      (e σ k).resolve_right (fun m => n (m.resolve_left (f σ k)))⟩⟩

end Xinghan.Joint
