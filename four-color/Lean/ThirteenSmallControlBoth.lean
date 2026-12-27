import ThirteenBoundaryCoreProject

/-! 穿过一个分量内点的两步路，以及两种分组在同一端点留下的邻点。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface Support Linkage Visible Hexagon Split SmallControl

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}


theorem Panel.via_control (P : Panel G v x l f c)
    (q : P.onBit j u) (m : P.start σ u = f (innerInk k r₀))
    (p : P.start σ a = f (outerInk r₀)) (r : P.start σ b = f (outerInk r₀))
    (ua : (cut G v).edge u a) (ub : (cut G v).edge u b) :
    P.innerWay j (fun _ => True) σ k r₀ a b :=
  .step (.step (.start ⟨⟨trivial,.inr p⟩,.inr ⟨p,u,trivial,m,q,.inl ((cut G v).symm ua)⟩⟩)
    (.inr (.inl ua)) ⟨⟨trivial,.inl m⟩,.inl ⟨m,q⟩⟩)
    (.inl (.inl ub)) ⟨⟨trivial,.inr r⟩,.inr ⟨r,u,trivial,m,q,.inl ((cut G v).symm ub)⟩⟩

theorem Panel.innerWay.neighbor (w : P.innerWay j M σ k r₀ a b) (m : P.start σ a = f (outerInk r₀)) :
    ∃ u, M u ∧ P.onBit j u ∧ P.start σ u = f (innerInk k r₀) ∧ (cut G v).edge u a := by
  have p := (Reduction.reverse_walk w).ends.2
  have z := p.resolve_left (fun h => P.layer_shift k r₀ (congrArg Prod.fst (h.1.symm.trans m)))
  obtain ⟨u,g,r,f,e⟩ := z.2
  exact ⟨u,g,f,r,(cut G v).symm (P.on_real f e)⟩

def Panel.bothInside (P : Panel G v x l f c) (j : K G v x l c) (M : V → Prop) (σ : Bits G v x l c) (a : V) :=
  ∀ u, P.onBit j u → ∃ w, M w ∧ P.onBit j w ∧ P.start σ w = P.start σ u ∧ (cut G v).edge w a

theorem Panel.inside_both (P : Panel G v x l f c) (o : P.outBC j)
    (m : P.start σ a = f (outerInk r₀))
    (g : ∀ k, P.innerWay j M σ k r₀ a b) : P.bothInside j M σ a := by
  intro u i
  have q := P.bit_two (j := j) (fun _ h => (o _ h).1) σ u i
  have r : ∃ k, P.start σ u = f (innerInk k r₀) := by
    cases r₀ <;> rcases q with z|z
    · exact ⟨false,z⟩
    · exact ⟨true,z⟩
    · exact ⟨true,z⟩
    exact ⟨false,z⟩
  obtain ⟨k,e⟩ := r
  obtain ⟨w,l,on,t,y⟩ := (g k).neighbor m
  exact ⟨w,l,on,t.trans e.symm,y⟩

end Xinghan.Joint
