import ThirteenOrderOnce

/-! 跨列读数可以独立取两对行号。第一帧从正向取，第七帧从反向取。 -/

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

theorem Ordered.Strip.relabel {E F : Bool → V → Prop} (g : Strip G E i₀ a l b)
    (f : Bool → Bool) (j : ∀ i, f (!i) = !f i) (m : ∀ i a, E i a → F (f i) a) :
    Strip G F (f i₀) a l b := by
  induction g with
  | stop e => exact .stop (m _ _ e)
  | step h e n _ ih => rw [j] at ih; exact .step (m _ _ h) e n ih

def Panel.fixedMark (P : Panel G v x l f c) (u : V) (i : Bool) (a : V) :=
  P.constant_neighbor u a (outerInk i)

theorem Panel.mark_strip (P : Panel G v x l f c)
    (g : Strip (cut G v) (P.fixedMark u) i₀ a L₀ b) (σ : Bits G v x l c) :
    Strip (cut G v) (P.mark σ u) i₀ a L₀ b :=
  g.relabel id (fun _ => rfl) (fun _ _ m => ⟨(cut G v).symm m.1,m.2 σ⟩)

theorem StarRun.Sole.reverse_strip (h : run.Sole u z) (hs : P.live δ)
    {ρ : P.revBits δ} (r : (P.reversePanel hs).start ρ = P.backOne σ)
    (g : Strip (cut G v) (P.fixedMark u) i₀ a L₀ b) :
    Strip (cut G v) ((P.reversePanel hs).mark ρ u) (!i₀) a L₀ b := by
  apply g.relabel Bool.not (fun _ => rfl)
  intro i y m
  have o : ¬ P.rSide y := by
    have good : P.passable u := .inr (by
      have on := h.left.1
      unfold Panel.onBit at on
      rw [on]
      simp)
    exact fun hy => (run.out _ h.left.1).2 (Walk.step hy (.inl m.1) good)
  have eq := (congrFun r y).trans ((P.back_one_out σ o).trans (m.2 σ))
  refine ⟨(cut G v).symm m.1,?_⟩
  cases i <;> exact eq

end Xinghan.Joint
