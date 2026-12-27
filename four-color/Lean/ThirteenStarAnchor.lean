import ThirteenStarBand
import ThirteenIsolation

/-! 把第一个时间读数还原为通往实际五圈的双色路。 -/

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


def Panel.allCross (P : Panel G v x l f c) :=
  ∀ (σ : Bits G v x l c) (b d : Color), b.1 ≠ d.1 →
    ∀ u ∈ l, Two (P.start σ) b d u →
      ∃ k, Link (cut G v).edge (P.start σ) b d u (x k)

theorem Trio.allCross (h : Trio P Q R) (bad : ¬ DoubleUse G v)
    (rim : RimLaw (cut G v).edge x) (k : P.tenFork Q R) : P.allCross := by
  have big : 2*P.space.length = (P.space ++ Q.space ++ R.space).length := by
    simp only [List.length_append]
    have a := k.1.1
    have b := k.1.2.1
    omega
  intro σ b d n u m e
  exact P.large_pinned bad rim h.full big (P.start_mem σ) b d n m e

def Panel.acWay (P : Panel G v x l f c) (σ : Bits G v x l c) :=
  Link (cut G v).edge (P.start σ) (f A) (f C)

def Panel.bdWay (P : Panel G v x l f c) (σ : Bits G v x l c) (U : V → Prop) :=
  Walk (cut G v).edge (fun b => U b ∧ Two (P.start σ) (f B) (f D) b) (x q) (x t)

theorem Panel.meets_s (P : Panel G v x l f c) (all : P.allCross)
    (mem : b ∈ l) (ac : Two (P.start σ) (f A) (f C) b)
    (miss : ¬ P.acWay σ (x p) b) : P.acWay σ (x s) b := by
  have ne : (f A).1 ≠ (f C).1 := by
    intro eq
    rcases Fixed.two_in_one_bit (f B) (f C) (f A) (fun h => nomatch P.chart.separate h)
      P.pair (eq.trans P.pair.symm) with h|h <;> exact nomatch P.chart.separate h
  obtain ⟨k,path⟩ := all σ _ _ ne b mem ac
  have ch := Twin.chart_of_same P.chart (valid (pin := lanePin x l) P.proper σ).2.1
  have last := path.ends
  have read : P.start σ (x k) = f (Shadow.raw k) := by
    have h := ch.read k
    cases k <;> exact h
  have allowed := last.imp (fun h => ch.separate (read.symm.trans h))
      (fun h => ch.separate (read.symm.trans h))
  have back := Reduction.reverse_walk path
  cases k with
  | p => exact (miss back).elim
  | q => simp [Shadow.raw] at allowed
  | r =>
    have start : Link (cut G v).edge (P.start σ) (f A) (f C) (x s) (x r) :=
      (Walk.start (x := x s) (.inr (ch.read s))).step (.inr (P.wheel.edge r)) (.inl (ch.read r))
    exact start.append back
  | s => exact back
  | t => simp [Shadow.raw] at allowed

theorem Panel.ac_one (P : Panel G v x l f c) (live : P.live σ)
    (a₀ : P.start σ a = f A) : P.acWay σ (x p) a ↔ P.history σ a 1 = A := by
  have z := valid (pin := lanePin x l) P.proper σ
  have ch := Twin.chart_of_same P.chart z.2.1
  have st := Fixed.role5_step P.wheel z.1 ch live.1 a 0 (by decide)
  change Roles.Step (P.history σ a 0) (P.history σ a 1) (P.acWay σ (x p) a) at st
  have read : f (P.history σ a 0) = P.start σ a := P.history_ink live 0 (by decide) a
  rw [P.chart.separate (read.trans a₀)] at st
  by_cases way : P.acWay σ (x p) a
  · simpa [Roles.Step,way] using st
  have h : P.history σ a 1 = D := by simpa [Roles.Step,way,Shadow.rev] using st
  simp [way,h]

end Xinghan.Joint
