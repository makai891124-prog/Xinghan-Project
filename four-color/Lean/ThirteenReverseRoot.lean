import ThirteenReversePinned

/-! 反向第一步接到 r 的区域在整个大块上相同。 -/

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


def Panel.fromR (_P : Panel G v x l f c) (y : V) :=
  Walk (cut G v).edge (fun z => z ∈ l ∧ mask c z ≠ (f B).1) (x r) y

noncomputable def Panel.backOne (P : Panel G v x l f c) (σ : Bits G v x l c) : V → Color :=
  P.closing (P.start σ)

theorem Panel.fromR_side (P : Panel G v x l f c) (h : P.fromR u) : P.rSide u :=
  Fixed.stay_inside h fun _ m => .inl m.ends.2

theorem Panel.fromR_eq (P : Panel G v x l f c) (σ : Bits G v x l c) :
    P.fromR u ↔ Link (cut G v).edge (P.start σ) (f D) (f A) (x r) u := by
  constructor
  · intro h
    exact Fixed.stay_inside h fun y m => (P.ad_two m.ends.2 σ).symm
  intro way
  refine Fixed.stay_inside way ?_
  intro a h
  have mem := Fixed.block_in_table P.wheel P.finite
    (o := r) (f := f ∘ Shadow.rev) (c := P.start σ) h
  refine ⟨mem,?_⟩
  intro bc
  rcases P.bc_two bc σ with b|b <;> rcases h.ends with d|d <;>
    exact nomatch P.chart.separate (b.symm.trans d)

theorem Panel.back_one_hit (P : Panel G v x l f c) (σ : Bits G v x l c)
    (h : P.fromR u) : P.backOne σ u = Kempe.flip (f D) (f A) (P.start σ u) :=
  Kempe.paint_in ((P.fromR_eq σ).mp h)

theorem Panel.back_one_miss (P : Panel G v x l f c) (σ : Bits G v x l c)
    (h : ¬ P.fromR u) : P.backOne σ u = P.start σ u :=
  Kempe.paint_out (fun k => h ((P.fromR_eq σ).mpr k))

theorem Panel.back_one_out (P : Panel G v x l f c) (σ : Bits G v x l c)
    (h : ¬ P.rSide u) : P.backOne σ u = P.start σ u :=
  P.back_one_miss σ (fun k => h (P.fromR_side k))

theorem Panel.back_one_mask (P : Panel G v x l f c) (σ : Bits G v x l c) :
    mask (P.backOne σ) = mask c := by
  have ch := Twin.chart_of_same P.chart (valid (pin := lanePin x l) P.proper σ).2.1
  have h : Two (P.start σ) (f D) (f A) (x r) := .inr (ch.read r)
  exact ((switch_projection_iff (cut G v).edge .fst h).mpr P.ad_bits.2.2.symm).symm.trans
    (P.space_spec.mp (P.start_mem σ)).2

theorem Panel.back_one_pair (P : Panel G v x l f c)
    (pair : P.onlyEdge σ τ u z) (hu : ¬ P.rSide u) (hz : ¬ P.rSide z) :
    P.backOne σ u = f B ∧ P.backOne σ z = f C ∧
    P.backOne τ u = f C ∧ P.backOne τ z = f B ∧
    ∀ a, P.backOne σ a ≠ P.backOne τ a ↔ a = u ∨ a = z := by
  rw [P.back_one_out σ hu,P.back_one_out σ hz,P.back_one_out τ hu,P.back_one_out τ hz]
  refine ⟨pair.1,pair.2.1,pair.2.2.1,pair.2.2.2.1,?_⟩
  intro y
  by_cases h : P.fromR y
  · have neq : y ≠ u := fun e => hu (e ▸ P.fromR_side h)
    have neq' : y ≠ z := fun e => hz (e ▸ P.fromR_side h)
    have same : P.start σ y = P.start τ y := by
      apply byContradiction
      intro e
      exact neq' (((pair.2.2.2.2 y).mp e).resolve_left neq)
    simp [P.back_one_hit σ h,P.back_one_hit τ h,same,neq,neq']
  rw [P.back_one_miss σ h,P.back_one_miss τ h]
  exact pair.2.2.2.2 y

end Xinghan.Joint
