import ThirteenOrderRows

/-! 对任意实际的返回行，在第七帧辨认反向两根。 -/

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

variable {θ : Bool}


open Crossing
variable {S : List (V → Color)}

open Ordered
variable {i₀ : Bool} {L₀ R₀ : List V}

variable {δ : Bits G v x l c} {η : Bits G v x l c'} {ξ : Bits G v x l c''}
variable {run : StarRun P Q R j p₀ q₀}

theorem Panel.reverse_tight (P : Panel G v x l f c) (hs : P.live δ)
    (bad : ¬DoubleUse G v) (lost : P.bothLost) (fill : TriangleSpan (cut G v).edge) :
    (P.reversePanel hs).tightRows :=
  (P.reversePanel hs).tight_of_links fill (P.rev_all_cross bad lost hs)
    ((P.reversePanel hs).all_live_of_bad bad)

theorem StarRun.Sole.seven_off (h : run.Sole u z) (rim : RimLaw (cut G v).edge x)
    (η : Bits G v x l c') (e : (cut G v).edge u a) : Q.history η a 2 ≠ C := by
  rw [←run.seven_two η a]
  have f := P.beat_at_seven ((h.lock rim).2 η)
  exact fun b => P.hist_ne (P.all_live_of_bad run.bad (run.ι η)) e 7 (f.trans b.symm)

theorem StarRun.Sole.seven_back (h : run.Sole u z) (rim : RimLaw (cut G v).edge x)
    (η : Bits G v x l c') : P.backOne (run.κ η) z = f B := by
  obtain ⟨_,k⟩ := h.backward rim η
  rw [P.back_one_out _ (run.out _ h.right.1).2]
  exact k.2.2.2.1

theorem StarRun.Sole.seven_other (h : run.Sole u z) (rim : RimLaw (cut G v).edge x)
    (η : Bits G v x l c') : (P.history (run.ι η) z 7 = A ↔ ¬P.priorWay (run.κ η) z) ∧
      (P.history (run.ι η) z 7 = B ↔ P.priorWay (run.κ η) z) := by
  rw [run.seven_two]
  exact P.c_seven Q (Q.all_live_of_bad run.bad η) (run.go.2.1 η)
    (P.finite.2 _ _ h.edge).2 (h.seven_back rim η) (h.seven_off rim η h.edge)

theorem StarRun.Sole.seven_reverse (h : run.Sole u z) (rim : RimLaw (cut G v).edge x)
    (hs : P.live δ) {ρ : P.revBits δ} (m : (P.reversePanel hs).start ρ = P.backOne (run.κ η))
    (p : P.constant_neighbor u d D) :
    (P.reversePanel hs).unlikeRoot ρ u z d ↔
      P.history (run.ι η) d 7 = P.history (run.ι η) z 7 := by
  rw [run.seven_two,run.seven_two]
  exact P.seven_same Q hs m (Q.all_live_of_bad run.bad η) (run.go.2.1 η)
    h.edge (h.seven_back rim η) (run.out_d h.left.1 p) p
    (h.seven_off rim η ((cut G v).symm p.1)) (h.seven_off rim η h.edge)

end Xinghan.Joint
