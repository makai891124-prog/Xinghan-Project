import ThirteenSplitAlign

/-! 一份实现中的纯内段，能排除全部行和两种分组中的外部连通。 -/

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


def Panel.innerWay (P : Panel G v x l f c) (j : K G v x l c) (M : V → Prop)
    (τ : Bits G v x l c) (k i : Bool) :=
  Split.segment (joinedGraph G v x)
    (Bridge.band M (P.start τ) (f (innerInk k i)) (f (outerInk i)))
    (Bridge.half (joinedGraph G v x) M (P.onBit j) (P.start τ)
      (f (innerInk k i)) (f (outerInk i)))

def Panel.barred (P : Panel G v x l f c) (j : K G v x l c) (a b : V) :=
  ∀ σ k, ¬P.bank j σ k a b

theorem Panel.innerWay.conflict (w : P.innerWay j M τ k' r₀ a b)
    (t : P.tightRows) (o : P.outBC j) (ab : a ≠ b) (m : P.nearJ j a)
    (q : P.start τ a = f (outerInk r₀))
    (g : P.bank j σ k a b) (same : P.sameClasses j σ τ) : False := by
  let r := P.axis σ k a
  have p := m.outer o σ k
  obtain ⟨ρ,off,inside⟩ := P.match_inner o σ τ k k' r r₀
  have ok := (P.joined_forest t τ).2.2.1
  have y := (P.joined_forest t ρ).2.2.2.2
  apply interior_impossible ab y ok (P.layer_shift k r).symm
    ((off _ m.1).trans p) q _ inside _ w
  · exact Fixed.stay_inside (g.two p) fun d k =>
      ⟨k.ends.1,by unfold Two; rw [off _ k.ends.1]; exact k.ends.2⟩
  rintro d col ⟨u,on,e⟩
  have z : P.nearJ j d := ⟨P.off_outer o col,u,on,P.on_real on e⟩
  exact (off _ z.1).trans (((same _ _ z m).mpr (col.trans q.symm)).trans p)

theorem Panel.innerWay.barrier (w : P.innerWay j M τ k' r₀ a b)
    (fill : TriangleSpan (cut G v).edge) (t : P.tightRows) (o : P.outBC j)
    (ab : a ≠ b) (m : P.nearJ j a)
    (q : P.start τ a = f (outerInk r₀)) : P.barred j a b := by
  intro σ k g
  obtain ⟨_,_,p,r⟩ := g.align fill t o m τ
  exact w.conflict t o ab m q p r

end Xinghan.Joint
