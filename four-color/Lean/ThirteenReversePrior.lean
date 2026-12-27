import ThirteenReverseRoot

/-! 倒数第一步恢复的是实际五圈读数。 -/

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


theorem Panel.fromR_rim (P : Panel G v x l f c) (h : P.live σ) (k : Seat) :
    P.fromR (x k) ↔ k = r := by
  have atT : ¬ P.fromR (x t) := fun a => P.rim_barrier h (P.fromR_side a)
  have t_ad : mask c (x t) ≠ (f B).1 :=
    fun z => P.ad_bits.2.1 ((congrArg Prod.fst (P.chart.read t)).symm.trans z)
  constructor
  · intro a
    have b := Walk.ends a
    cases k with
    | r => rfl
    | q => exact (b.2 (congrArg Prod.fst (P.chart.read q))).elim
    | s => exact (b.2 ((congrArg Prod.fst (P.chart.read s)).trans P.pair.symm)).elim
    | t => exact (atT a).elim
    | p =>
      have edge : (cut G v).edge (x t) (x p) := P.wheel.edge t
      exact (atT (Walk.step a (.inr edge) ⟨Fixed.in_table P.wheel P.finite t,t_ad⟩)).elim
  rintro rfl
  exact Walk.start ⟨Fixed.in_table P.wheel P.finite r,
    fun z => P.ad_bits.1 ((congrArg Prod.fst (P.chart.read r)).symm.trans z)⟩

theorem Panel.back_one_prior (P : Panel G v x l f c) (h : P.live σ) :
    P.prior (P.backOne σ) := by
  have valid := (P.space_spec.mp (P.start_mem σ)).1
  have ch := Twin.chart_of_same P.chart valid.2
  refine ⟨Fixed.move_good valid.1 x r _,⟨?_,?_⟩,?_⟩
  · intro a b eq
    have k : Shadow.rev a = Shadow.rev b := P.chart.separate eq
    exact (Shadow.tau_rev a).symm.trans ((congrArg Shadow.tau k).trans (Shadow.tau_rev b))
  · intro k
    change P.backOne σ (x (Shadow.atSeat r k)) = _
    by_cases e : Shadow.atSeat r k = r
    · rw [e,P.back_one_hit σ ((P.fromR_rim h r).mpr rfl),
        show P.start σ (x r) = f A from ch.read r,Kempe.flip_right]
      cases k <;> first | rfl | cases e
    rw [P.back_one_miss σ (fun a => e ((P.fromR_rim h _).mp a))]
    cases k with
    | p => exact (e rfl).elim
    | q => exact ch.read s
    | r => exact ch.read t
    | s => exact ch.read p
    | t => exact ch.read q
  intro y off
  exact (P.back_one_miss σ (fun a => off (Walk.ends a).1)).trans (valid.2 y (.inl off))

theorem Panel.back_one_pinned (P : Panel G v x l f c) (bad : ¬ DoubleUse G v)
    (lost : P.bothLost) (σ : Bits G v x l c)
    (b d : Color) (ne : b.1 ≠ d.1) (mu : u ∈ l) (inPair : Two (P.backOne σ) b d u) :
    ∃ k, Link (cut G v).edge (P.backOne σ) b d u (x k) :=
  P.prior_pinned bad lost (P.back_one_prior (P.all_live_of_bad bad σ))
    (P.back_one_mask σ) b d ne mu inPair

end Xinghan.Joint
