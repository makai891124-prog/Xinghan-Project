import ThirteenOrderException

/-! 两根断开处两端的第一帧读数相反，且分别等于各自行中读 C 的控制点。 -/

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

theorem Panel.split_reads (P : Panel G v x l f c) (e : P.onlyEdge σ τ u z)
    (hs : P.live σ) (ht : P.live τ) (h : P.splitEnds σ u z a b) :
    P.history σ a 1 = P.history σ z 1 ∧ P.history τ b 1 = P.history τ u 1 ∧
    ((P.history σ a 1 = A ∧ P.history τ b 1 = D) ∨
     (P.history σ a 1 = D ∧ P.history τ b 1 = A)) := by
  have m := P.only_reverse e
  have g := P.split_reverse e h
  have p := (P.unlike_read e hs h.1).mp (P.unlike_of_split e hs h)
  have q := (P.unlike_read m ht g.1).mp (P.unlike_of_split m ht g)
  have l {i j} (w : Walk (cut G v).edge (P.offEdge σ u z A C) i j) :
      P.acWay σ i j := Fixed.stay_inside w fun _ t => t.ends.2.2
  have r {i j} (w : Walk (cut G v).edge (P.offEdge σ u z A C) i j) :
      P.acWay τ i j := Fixed.stay_inside w fun _ t => P.gain_at e t.ends.2.2 t.ends.2.1
  refine ⟨p,q,?_⟩
  rcases P.split_real h with ⟨s,t⟩|⟨s,t⟩
  · exact .inl ⟨(P.ac_one hs h.1.2).mp (Reduction.reverse_walk (l s)),
      q.trans ((P.c_one ht m.2.1).1.mp ((Reduction.reverse_walk (r s)).step
        (.inr h.1.1) (.inr m.2.1)))⟩
  exact .inr ⟨p.trans ((P.c_one hs e.2.1).1.mp ((l t).step (.inr h.2.1.1) (.inr e.2.1))),
    (P.ac_one ht g.1.2).mp (r t)⟩

theorem Panel.split_row (P : Panel G v x l f c) (t : P.tightRows)
    (e : (cut G v).edge u z) (k : P.onlyEdge σ τ u z)
    (hs : P.live σ) (h : P.splitEnds σ u z a b) (r : P.outerSpoke σ u A d) :
    P.history σ d 1 = P.history σ z 1 ↔ d = a := by
  rw [← P.unlike_read k hs r]
  have p := P.unlike_of_split k hs h
  exact ⟨fun w => P.unlike_unique t e k w p,by rintro rfl; exact p⟩

end Xinghan.Joint
