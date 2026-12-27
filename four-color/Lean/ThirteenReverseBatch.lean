import ThirteenReverseArc

/-! 固定同一对 D 点，保留前驱行与实际返回行之间的映射。 -/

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


include run

theorem StarRun.out_d (on : P.onBit j u) (edge : P.constant_neighbor u d D) :
    ¬ P.rSide d := by
  have good : P.passable u := .inr (by
    unfold Panel.onBit at on
    rw [on]
    simp)
  exact fun h => (run.out _ on).2 (Walk.step h (.inl edge.1) good)

theorem StarRun.seven_two (η : Bits G v x l c') (y : V) :
    P.history (run.ι η) y 7 = Q.history η y 2 := by
  change Fixed.runRole G v x f (P.half (run.ι η)) 2 y = Fixed.runRole G v x f (Q.start η) 2 y
  rw [show P.half (run.ι η) = Q.start η from run.go.1 η]

theorem StarRun.seven_root (on : P.onBit j u) (edge : P.constant_neighbor u d D)
    (miss : P.history (run.ι η) d 7 ≠ C) :
    (P.history (run.ι η) d 7 = A ↔
      Link (cut G v).edge (P.backOne (run.κ η)) (f D) (f B) (x t) d) ∧
    (P.history (run.ι η) d 7 = B ↔
      ¬ Link (cut G v).edge (P.backOne (run.κ η)) (f D) (f B) (x t) d) := by
  rw [run.seven_two] at miss ⊢
  exact P.read_seven Q (Q.all_live_of_bad run.bad η) (run.go.2.1 η)
    (P.finite.2 _ _ edge.1).1 (run.out_d on edge) (edge.2 _) miss

theorem StarRun.seven_split (on : P.onBit j u) (band : P.band j p₀ u) :
    ∃ d e, P.constant_neighbor u d D ∧ P.constant_neighbor u e D ∧
      ∀ σ, σ j = q₀ →
        Link (cut G v).edge (P.backOne σ) (f D) (f B) (x t) d ∧
        ¬ Link (cut G v).edge (P.backOne σ) (f D) (f B) (x t) e := by
  obtain ⟨_,_,d,e,_,_,a,b,m⟩ := band
  refine ⟨d,e,a,b,?_⟩
  intro σ flag
  obtain ⟨η,rfl⟩ := (run.k σ).mp flag
  obtain ⟨_,_,ad,be⟩ := m _ ((run.h _).mpr ⟨η,rfl⟩)
  exact ⟨(run.seven_root on a (fun e => nomatch ad.symm.trans e)).1.mp ad,
    (run.seven_root on b (fun e => nomatch be.symm.trans e)).2.mp be⟩

end Xinghan.Joint
