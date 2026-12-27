import ThirteenReverseWheel

/-! 换读五圈不丢行。大块每份实现恰可作反向板上的一份实现。 -/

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


abbrev Panel.revBits (_P : Panel G v x l f c) (σ : Bits G v x l c) :=
  Bits G v (x ∘ mirrorSeat) l (_P.backOne σ)

theorem Panel.rev_all_cross (P : Panel G v x l f c)
    (bad : ¬ DoubleUse G v) (lost : P.bothLost) (hs : P.live σ) :
    (P.reversePanel hs).allCross := by
  intro ρ b d n a ma colors
  have M := (P.reversePanel hs).space_spec.mp ((P.reversePanel hs).start_mem ρ)
  have k := P.prior_other (P.back_one_prior hs) M.1
  obtain ⟨i,path⟩ := P.prior_pinned bad lost k (M.2.trans (P.back_one_mask _)) b d n ma colors
  refine ⟨mirrorSeat i,?_⟩
  rwa [Function.comp_apply,mirror_seat_twice]

theorem Panel.rev_has (P : Panel G v x l f c) (hs : P.live σ) (ht : P.live τ) :
    ∃ ρ, (P.reversePanel hs).start ρ = P.backOne τ := by
  have first := P.back_one_prior hs
  have second := P.back_one_prior ht
  suffices P.backOne τ ∈ (P.reversePanel hs).space by
    obtain ⟨ρ,e⟩ := (P.reversePanel hs).space_code this
    exact ⟨ρ,e.symm⟩
  apply (P.reversePanel hs).space_spec.mpr
  refine ⟨⟨second.1,?_⟩,(P.back_one_mask τ).trans (P.back_one_mask σ).symm⟩
  rintro y (off|⟨a,rfl⟩)
  · exact (second.2.2 y off).trans (first.2.2 y off).symm
  have l := (P.reversePanel hs).chart.read a
  have r := (P.reversePanel ht).chart.read a
  cases a <;> exact r.trans l.symm

theorem Panel.rev_from (P : Panel G v x l f c) (bad : ¬ DoubleUse G v) (hs : P.live σ)
    (ρ : P.revBits σ) : ∃ τ, (P.reversePanel hs).start ρ = P.backOne τ := by
  have M := (P.reversePanel hs).space_spec.mp ((P.reversePanel hs).start_mem ρ)
  have k := P.prior_other (P.back_one_prior hs) M.1
  obtain ⟨τ,e⟩ := P.space_code (P.space_spec.mpr ⟨P.closing_legal bad k,
    (P.closing_mask k).trans (M.2.trans (P.back_one_mask _))⟩)
  refine ⟨τ,?_⟩
  unfold backOne
  rw [← e]
  exact (Fixed.move_twice G v x r (f ∘ Shadow.rev) _).symm

theorem Panel.rev_neighbor (P : Panel G v x l f c) (bad : ¬ DoubleUse G v)
    (hs : P.live σ) (outside : ¬ P.rSide a) (h : P.constant_neighbor u a D) :
    (P.reversePanel hs).constant_neighbor u a A := by
  refine ⟨h.1,?_⟩
  intro ρ
  obtain ⟨τ,eq⟩ := P.rev_from bad hs ρ
  exact (congrFun eq a).trans ((P.back_one_out τ outside).trans (h.2 τ))

end Xinghan.Joint
