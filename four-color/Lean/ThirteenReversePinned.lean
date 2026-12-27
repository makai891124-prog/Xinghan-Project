import ThirteenReverseMap

/-! 给前驱中的所有跨组双色分量定位五圈端点。 -/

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


theorem Panel.prior_same (P : Panel G v x l f c) (h : P.prior d₁)
    (step : Actual (cut G v).edge (lanePin x l) d₁ c') : P.prior c' := by
  obtain ⟨_,good,same,_⟩ := step.common
  refine ⟨good,⟨h.2.1.separate,?_⟩,
    fun y off => (same y (.inl off)).trans (h.2.2 y off)⟩
  intro i
  exact (same _ (.inr ⟨Shadow.atSeat r i,rfl⟩)).trans (h.2.1.read i)

theorem Panel.prior_isolated (P : Panel G v x l f c)
    (bad : ¬ DoubleUse G v) (lost : P.bothLost)
    (h : P.prior d₁) (old : mask d₁ = mask c)
    (step : Actual (cut G v).edge (lanePin x l) d₁ c') :
    mask c' = mask c := by
  have k := P.prior_same h step
  have member := P.space_spec.mpr ⟨P.closing_legal bad h,(P.closing_mask h).trans old⟩
  obtain ⟨σ,eq⟩ := P.space_code member
  apply byContradiction
  intro n
  have n' := fun e => n ((P.closing_mask k).symm.trans e)
  obtain ⟨i,w,bi,cw,mi,mw⟩ := lost σ _ (P.closing_legal bad k) n'
  rw [P.closing_mask k] at mi mw
  rw [← eq] at bi cw
  have maskOld := P.closing_mask h
  rw [P.closing_bc (d₁ := d₁) ((congrFun maskOld i).symm.trans (congrArg Prod.fst bi))] at bi
  rw [P.closing_bc (d₁ := d₁) ((congrFun maskOld w).symm.trans
    ((congrArg Prod.fst cw).trans P.pair.symm))] at cw
  have changed {a} (diff : mask c' a ≠ mask c a) : c' a ≠ d₁ a :=
    fun e => diff ((congrArg Prod.fst e).trans (congrFun old a))
  obtain ⟨_,_,b,d,_,inside,_,turn⟩ := step
  have neq : f B ≠ f C := fun e => nomatch P.chart.separate e
  have equal : b.1 = d.1 := by
    rcases Twin.must_use turn ⟨i,bi,changed mi⟩ with a|a <;>
      rcases Twin.must_use turn ⟨w,cw,changed mw⟩ with z|z
    · exact (neq (a.trans z.symm)).elim
    · rw [← a,← z]; exact P.pair
    · rw [← a,← z]; exact P.pair.symm
    · exact (neq (a.trans z.symm)).elim
  apply n
  rw [turn]
  exact ((switch_projection_iff (cut G v).edge .fst inside).mpr equal).symm.trans old

theorem Panel.prior_pinned (P : Panel G v x l f c)
    (bad : ¬ DoubleUse G v) (lost : P.bothLost)
    (h : P.prior d₁) (old : mask d₁ = mask c)
    (b d : Color) (ne : b.1 ≠ d.1) (mu : u ∈ l) (inPair : Two d₁ b d u) :
    ∃ j, Link (cut G v).edge d₁ b d u (x j) := by
  apply byContradiction
  intro no
  have free (z) (path : Link (cut G v).edge d₁ b d u z) : ¬ lanePin x l z := by
    have table : z ∈ l := by
      induction path with
      | start => exact mu
      | step _ e _ _ =>
        exact e.elim (fun k => (P.finite.2 _ _ k).2) (fun k => (P.finite.2 _ _ k).1)
    rintro (off|⟨j,rfl⟩)
    · exact off table
    exact no ⟨j,path⟩
  have step : Actual (cut G v).edge (lanePin x l) d₁
      (Kempe.switchAt (cut G v).edge d₁ b d u) :=
    ⟨fun {_ _} e => h.1 _ _ e,u,b,d,fun e => ne (congrArg Prod.fst e),inPair,free,rfl⟩
  have same := P.prior_isolated bad lost h old step
  exact ne ((switch_projection_iff (cut G v).edge .fst inPair).mp (old.trans same.symm))

end Xinghan.Joint
