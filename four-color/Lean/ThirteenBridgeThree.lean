import ThirteenBridgeGate

/-! 同块的不同邻点各有真实的外侧 BC 邻点。分裂的位置也有这样的邻点。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}

theorem Panel.nearJ.to_gate (g : P.nearJ j a) (t : P.tightRows) (o : P.outBC j)
    (n : a ≠ b) (m : P.bank j σ k a b) : P.gateJ j a := by
  have p := g.outer o σ k
  obtain ⟨i,e,w⟩ := first_hit (Reduction.reverse_walk (m.two p)) n.symm
  have f := (P.joined_forest t σ).2.2.1
  have h := w.ends.1.2.resolve_right (fun l => f _ _ e (p.trans l.symm))
  exact P.exterior_gate o g w.ends.1.1 h e

theorem Panel.splice.gate (p : P.splice j τ k r₀ M a b) (out : P.outBC j) :
    ∃ z, z ≠ a ∧ z ≠ b ∧ M z ∧ P.gateJ j z ∧ P.start τ z = f (outerInk r₀) := by
  obtain ⟨z,h,g,m,c₀,⟨u,_,_,on,e⟩,w,_,col,off,l⟩ := p
  have n : P.nearJ j z := ⟨P.off_outer out c₀,u,on,P.on_real on e⟩
  exact ⟨z,h,g,m,P.exterior_gate out n off col l,c₀⟩

theorem Panel.bank.end_color (p : P.bank j σ k a b)
    (m : P.nearJ j b) (out : P.outBC j) :
    P.start σ b = f (outerInk (P.axis σ k a)) := by
  rw [m.outer out σ k,p.ends.2]

theorem Panel.nearJ.member (g : P.nearJ j a) : a ∈ l := by
  obtain ⟨_,_,_,m⟩ := g
  exact (P.finite.2 _ _ m).1

theorem Panel.paths_exist (P : Panel G v x l f c) (t : P.tightRows)
    (m : P.nearJ j a) (n : P.nearJ j b)
    (p : P.start τ a = f (outerInk r₀)) (q : P.start τ b = f (outerInk r₀)) (k : Bool) :
    P.follows τ k r₀ (fun _ => True) a b :=
  Fixed.stay_inside (P.layer_path t m.member n.member p q k)
    (fun _ h => ⟨trivial,h.ends⟩)
end Xinghan.Joint
