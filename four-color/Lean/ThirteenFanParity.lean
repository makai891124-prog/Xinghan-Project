import ThirteenFanFinish

/-! 另取一个整数边权。每个接触面只给一个正单位或负单位，外圈全为零。 -/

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

variable {i₁ i₂ i₃ i₄ i₅ i₆ : V} {k₁ k₂ k₃ k₄ k₅ k₆ : V}
variable {y m n : V} {δ : Bits G v x l c}


noncomputable def Panel.markA (P : Panel G v x l f c) (a : V) : Int :=
  unitOf (P.start (fun _ => false) a = f A)

noncomputable def Panel.markB (P : Panel G v x l f c) (a : V) : Int :=
  unitOf (P.start (fun _ => false) a = f B)

noncomputable def Panel.parityEdge (P : Panel G v x l f c) (j : K G v x l c)
    (a b : V) : Int :=
  if P.onBit j a then
    if P.onBit j b then P.markB a - P.markB b else P.markA b
  else if P.onBit j b then - P.markA a else 0

theorem Panel.parity_reverse (P : Panel G v x l f c) (j : K G v x l c) (a b : V) :
    P.parityEdge j a b = -P.parityEdge j b a := by
  by_cases k : P.onBit j a <;> by_cases h : P.onBit j b <;>
    simp [parityEdge,k,h] <;> omega

theorem Panel.ad_mark (P : Panel G v x l f c) (one : (P.frame a).ad)
    (two : (P.frame b).ad) (edge : (cut G v).edge a b) :
    P.markA a - P.markA b = 1 ∨ P.markA a - P.markA b = -1 := by
  let σ : Bits G v x l c := fun _ => false
  have neq : P.start σ a ≠ P.start σ b := (P.space_spec.mp (P.start_mem σ)).1.1 _ _ edge
  have da : f D ≠ f A := fun e => nomatch P.chart.separate e
  change unitOf (P.start σ a = f A) - unitOf (P.start σ b = f A) = 1 ∨
    unitOf (P.start σ a = f A) - unitOf (P.start σ b = f A) = -1
  rcases P.ad_two (P.frame_ad.mp one) σ with h|h <;>
    rcases P.ad_two (P.frame_ad.mp two) σ with k|k <;>
    first | exact (neq (h.trans k.symm)).elim | simp [unitOf,h,k,da]

theorem Panel.bc_mark (P : Panel G v x l f c) (one : (P.frame a).bc)
    (two : (P.frame b).bc) (edge : (cut G v).edge a b) :
    P.markB a - P.markB b = 1 ∨ P.markB a - P.markB b = -1 := by
  let σ : Bits G v x l c := fun _ => false
  have neq : P.start σ a ≠ P.start σ b := (P.space_spec.mp (P.start_mem σ)).1.1 _ _ edge
  have cb : f C ≠ f B := fun e => nomatch P.chart.separate e
  change unitOf (P.start σ a = f B) - unitOf (P.start σ b = f B) = 1 ∨
    unitOf (P.start σ a = f B) - unitOf (P.start σ b = f B) = -1
  rcases P.bc_two (P.frame_bc.mp one) σ with h|h <;>
    rcases P.bc_two (P.frame_bc.mp two) σ with k|k <;>
    first | exact (neq (h.trans k.symm)).elim | simp [unitOf,h,k,cb]

theorem Panel.parity_corner (P : Panel G v x l f c)
    (out : P.outBC j) (ab : (cut G v).edge a b) (bd : (cut G v).edge b d)
    (da : (cut G v).edge d a) (on : P.onBit j a) :
    let n := P.parityEdge j a b + P.parityEdge j b d + P.parityEdge j d a
    n = 1 ∨ n = -1 := by
  have ad := (cut G v).symm da
  by_cases ob : P.onBit j b
  · have f₁ := P.bc_mark (out _ on).1 (out _ ob).1 ab
    by_cases od : P.onBit j d
    · have f₂ := P.bc_mark (out _ ob).1 (out _ od).1 bd
      have f₃ := P.bc_mark (out _ od).1 (out _ on).1 da
      omega
    simp [parityEdge,on,ob,od]
    omega
  by_cases od : P.onBit j d
  · have f₃ := P.bc_mark (out _ od).1 (out _ on).1 da
    simp [parityEdge,on,ob,od]
    omega
  have k := P.ad_mark ((P.adjacent_row out on ab).resolve_left ob).1
    ((P.adjacent_row out on ad).resolve_left od).1 bd
  simp [parityEdge,on,ob,od]
  omega

end Xinghan.Joint
