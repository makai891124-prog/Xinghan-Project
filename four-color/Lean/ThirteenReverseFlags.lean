import ThirteenReverseDual

/-! 分开初始行的单翻配对与十步映射的实际前驱。 -/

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

variable (run : StarRun P Q R j p₀ q₀)
variable {δ : Bits G v x l c} {η : Bits G v x l c'}


theorem Panel.prior_apart (P : Panel G v x l f c) (bad : ¬ DoubleUse G v)
    (ht : Link (cut G v).edge (P.backOne σ) (f D) (f B) (x t) d)
    (hq : Link (cut G v).edge (P.backOne σ) (f D) (f B) (x q) d) : False := by
  have h := P.all_live_of_bad bad σ
  obtain ⟨ρ,m⟩ := P.rev_has h h
  rw [← m] at ht hq
  let M := P.reversePanel h
  exact M.roots_apart (M.all_live_of_bad bad ρ) ht hq

theorem Panel.beat_at_seven (P : Panel G v x l f c) (k : P.beat σ u) :
    P.history σ u 7 = C := by
  have a := k.2.2.2.2
  simp only [tape10,prefix5,List.cons_append,List.nil_append,List.cons.injEq] at a
  grind only

include run

theorem StarRun.seven_actual (s : run.site fs u) (e : P.constant_neighbor u d D)
    (adj : run.κ η = σ) :
    (P.history (run.ι η) d 7 = A ↔
      Link (cut G v).edge (P.backOne σ) (f D) (f B) (x t) d) ∧
    (P.history (run.ι η) d 7 = B ↔
      ¬ Link (cut G v).edge (P.backOne σ) (f D) (f B) (x t) d) := by
  have r := P.beat_at_seven (s.2.2.2.2 η)
  have miss : P.history (run.ι η) d 7 ≠ C :=
    fun a => P.hist_ne (P.all_live_of_bad run.bad (run.ι η)) e.1 7 (a.trans r.symm)
  subst σ
  exact run.seven_root s.1.1 e miss

def StarRun.sevenReading (σ τ : Bits G v x l c) (u z d : V)
    (ξ : Bits G v x l c'') (η : Bits G v x l c') :=
  ((P.history (run.ι' ξ) d 7 = A ∧ P.history (run.ι η) d 7 = B ∧
      P.priorBD σ (x t) d u ∧ P.priorBD τ (x q) d z) ∨
     (P.history (run.ι' ξ) d 7 = B ∧ P.history (run.ι η) d 7 = A ∧
      P.priorBD σ (x q) d u ∧ P.priorBD τ (x t) d z))

def StarRun.sevenAcross (σ τ : Bits G v x l c) (u z d : V) :=
  (∃ ξ η, run.κ' ξ = σ ∧ run.κ η = τ) ∧
  ∀ ξ η, run.κ' ξ = σ → run.κ η = τ → run.sevenReading σ τ u z d ξ η

theorem StarRun.seven_exchange (one : run.site fs u) (two : run.flip.site fs z)
    (flag : σ j = p₀) (other : τ j = q₀)
    (a : P.constant_neighbor u d D) (b : P.constant_neighbor z d D)
    (prior : P.priorSwap σ τ u z d) :
    run.sevenAcross σ τ u z d := by
  obtain ⟨ξ,r⟩ := (run.k' σ).mp flag
  obtain ⟨η,q⟩ := (run.k τ).mp other
  refine ⟨⟨ξ,η,r,q⟩,?_⟩
  intro ξ η r q
  have left := run.flip.seven_actual two b r
  have right := run.seven_actual one a q
  rcases prior.2.2 with ⟨i,j⟩|⟨i,j⟩
  · exact .inl ⟨left.1.mpr i.1,right.2.mpr (fun h => P.prior_apart run.bad h j.1),i,j⟩
  exact .inr ⟨left.2.mpr (fun h => P.prior_apart run.bad h i.1),right.1.mpr j.1,i,j⟩

end Xinghan.Joint
