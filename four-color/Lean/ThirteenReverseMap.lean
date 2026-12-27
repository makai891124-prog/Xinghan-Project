import ThirteenReverseGate

/-! 倒数第一步的色名对齐。先在真实图上刻画允许的前驱。 -/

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


def Panel.prior (_P : Panel G v x l f c) (d : V → Color) :=
  Good G v d ∧ Shadow.Chart (d ∘ x) r (f ∘ Shadow.rev) ∧ ∀ y ∉ l, d y = c y

noncomputable def Panel.closing (_P : Panel G v x l f c) (d : V → Color) :=
  Fixed.move G v x r (f ∘ Shadow.rev) d

theorem Panel.ad_bits (P : Panel G v x l f c) :
    (f A).1 ≠ (f B).1 ∧ (f D).1 ≠ (f B).1 ∧ (f A).1 = (f D).1 := by
  have one : (f A).1 ≠ (f B).1 := by
    intro eq
    rcases Fixed.two_in_one_bit (f B) (f C) (f A) (fun h => nomatch P.chart.separate h)
      P.pair eq with h|h <;> exact nomatch P.chart.separate h
  have two : (f D).1 ≠ (f B).1 := by
    intro eq
    rcases Fixed.two_in_one_bit (f B) (f C) (f D) (fun h => nomatch P.chart.separate h)
      P.pair eq with h|h <;> exact nomatch P.chart.separate h
  exact ⟨one,two,(Bool.eq_not_of_ne one).trans (Bool.eq_not_of_ne two).symm⟩

theorem Panel.closing_mask (P : Panel G v x l f c) (h : P.prior d₁) :
    mask (P.closing d₁) = mask d₁ := by
  have start : d₁ (x r) = f D := h.2.1.read p
  exact ((switch_projection_iff (cut G v).edge .fst
    (show Two d₁ (f D) (f A) (x r) from .inl start)).mpr P.ad_bits.2.2.symm).symm

theorem Panel.closing_bc (P : Panel G v x l f c)
    (bc : mask d₁ u = (f B).1) : P.closing d₁ u = d₁ u := by
  have no : ¬ Link (cut G v).edge d₁ (f D) (f A) (x r) u := by
    intro path
    rcases path.ends with e|e
    · exact P.ad_bits.2.1 ((congrArg Prod.fst e).symm.trans bc)
    exact P.ad_bits.1 ((congrArg Prod.fst e).symm.trans bc)
  exact Kempe.paint_out no

theorem Panel.closing_legal (P : Panel G v x l f c) (bad : ¬ DoubleUse G v)
    (h : P.prior d₁) : P.legal (P.closing d₁) := by
  have sep : ¬ Fixed.Block G v x r (f ∘ Shadow.rev) d₁ (Fixed.pos x r s) :=
    fun z => bad (Fixed.collision_wins P.wheel h.1 h.2.1 z)
  have chart := Fixed.move_chart P.wheel h.2.1 sep
  refine ⟨Fixed.move_good h.1 x r _,?_⟩
  rintro y (off | ⟨k,rfl⟩)
  · have no : ¬ Link (cut G v).edge d₁ (f D) (f A) (x r) y := by
      intro path
      have mem : y ∈ l := by
        induction path with
        | start => exact (P.finite.2 _ _ (P.wheel.edge r)).1
        | step _ e _ _ =>
          exact e.elim (fun a => (P.finite.2 _ _ a).2) (fun a => (P.finite.2 _ _ a).1)
      exact off mem
    exact (Kempe.paint_out no).trans (h.2.2 y off)
  have read := chart.read k
  have ref := P.chart.read k
  cases k <;> exact read.trans ref.symm

end Xinghan.Joint
