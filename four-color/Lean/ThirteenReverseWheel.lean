import ThirteenReversePrior

/-! 在倒数第一步前反向读五圈，沿用已证的正向分离定理。 -/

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

variable {S : List (V → Color)}


def mirrorSeat : Seat → Seat
  | p => t
  | q => s
  | r => r
  | s => q
  | t => p

def mirrorInk : Ink → Ink
  | A => D
  | B => C
  | C => B
  | D => A

theorem mirror_seat_twice (k : Seat) : mirrorSeat (mirrorSeat k) = k := by cases k <;> rfl

theorem mirror_ink_twice (k : Ink) : mirrorInk (mirrorInk k) = k := by cases k <;> rfl

theorem mirror_wheel (w : Fixed.Wheel G v x) : Fixed.Wheel G v (x ∘ mirrorSeat) where
  planar := w.planar
  rim := by
    change Reduction.Rim G v [x t,x s,x r,x q,x p]
    have eq : [x t,x s,x r,x q,x p] = [x p,x q,x r,x s,x t].reverse := rfl
    rw [eq]
    exact ⟨(List.reverse_perm _).nodup_iff.mpr w.rim.1,fun y =>
      (List.mem_reverse).trans (w.rim.2 y)⟩
  ring i := by
    have k : Shadow.next (mirrorSeat (Shadow.next i)) = mirrorSeat i := by cases i <;> rfl
    have e := w.ring (mirrorSeat (Shadow.next i))
    rw [k] at e
    exact G.symm e

theorem Panel.reflect_prior (P : Panel G v x l f c) (h : P.prior d₁) :
    Panel G v (x ∘ mirrorSeat) l (f ∘ mirrorInk) d₁ where
  wheel := mirror_wheel P.wheel
  finite := P.finite
  proper := h.1
  chart := by
    constructor
    · intro a b k
      have e : mirrorInk a = mirrorInk b := P.chart.separate k
      exact (mirror_ink_twice a).symm.trans ((congrArg mirrorInk e).trans (mirror_ink_twice b))
    intro i
    cases i with
    | p => exact h.2.1.read r
    | q => exact h.2.1.read q
    | r => exact h.2.1.read p
    | s => exact h.2.1.read t
    | t => exact h.2.1.read s
  pair := P.pair.symm

theorem Panel.reversePanel (P : Panel G v x l f c) (hs : P.live σ) :
    Panel G v (x ∘ mirrorSeat) l (f ∘ mirrorInk) (P.backOne σ) :=
  P.reflect_prior (P.back_one_prior hs)

theorem Panel.prior_other (P : Panel G v x l f c) (h : P.prior d₁)
    (o : (P.reflect_prior h).legal c') : P.prior c' := by
  refine ⟨o.1,⟨h.2.1.separate,?_⟩,fun y k => (o.2 y (.inl k)).trans (h.2.2 y k)⟩
  intro k
  have pin : lanePin (x ∘ mirrorSeat) l (x (Shadow.atSeat r k)) :=
    .inr ⟨mirrorSeat (Shadow.atSeat r k),congrArg x (mirror_seat_twice _)⟩
  exact (o.2 _ pin).trans (h.2.1.read k)

end Xinghan.Joint
