import ThirteenStreamReal

/-! 在有净量的邻边上，初色是否在整块中固定会逐步传递。 -/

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


open Crossing Ordered Xinghan.Joint.Stream
variable {S : List (V → Color)}

variable {i₀ : Bool} {L₀ R₀ : List V}

variable {δ : Bits G v x l c} {η : Bits G v x l c'} {ξ : Bits G v x l c''}
variable {run : StarRun P Q R j p₀ q₀}

def Panel.held (P : Panel G v x l f c) (a : V) :=
  ∀ σ τ, P.start σ a = P.start τ a

theorem Panel.neighbor_held (P : Panel G v x l f c) {i : Ink}
    (h : P.constant_neighbor u a i) : P.held a :=
  fun σ τ => (h.2 σ).trans (h.2 τ).symm

theorem StarRun.Sole.step_held (h : run.Sole u z) (surf : Surface (cut G v).edge x fs)
    (m : P.held a) (e : active (shore fs u z) a b) : P.held b := by
  obtain ⟨ua,ub,ab,l',r⟩ := counted_edge surf e
  intro σ τ
  have x₀ := h.ink ua l' σ
  have y₀ := h.ink ub r σ
  have z₀ := h.ink ub r τ
  have f₀ : P.start σ a ≠ P.start σ b := (valid (pin := lanePin x l) P.proper σ).1 _ _ ab
  have t₀ : P.start τ a ≠ P.start τ b := (valid (pin := lanePin x l) P.proper τ).1 _ _ ab
  have w := m σ τ
  grind only

theorem StarRun.Sole.first_held (h : run.Sole u z) (surf : Surface (cut G v).edge x fs)
    (r : Strand (shore fs u z) b L₀ d) (m : a ∈ b :: L₀) (f₀ : P.held a) : P.held b := by
  induction r with
  | stop => simp at m; subst a; exact f₀
  | step e _ _ ih =>
    rcases List.mem_cons.mp m with rfl|g
    · exact f₀
    exact h.step_held surf (ih g) (reverse_flow e)

theorem StarRun.Sole.held_strip (h : run.Sole u z) (surf : Surface (cut G v).edge x fs)
    (r : Strand (shore fs u z) a L₀ d) (m : P.mark σ u i₀ a) (f₀ : P.held a) :
    Strip (cut G v) (P.fixedMark u) i₀ a L₀ d := by
  induction r generalizing i₀ with
  | stop => exact .stop ⟨(cut G v).symm m.1,fun ξ => (f₀ ξ σ).trans m.2⟩
  | @step a b d l₀ e n _ ih =>
    obtain ⟨_,ub,ab,_,k⟩ := counted_edge surf e
    refine .step ⟨(cut G v).symm m.1,fun ξ => (f₀ ξ σ).trans m.2⟩ ab n
      (ih ⟨ub,?_⟩ (h.step_held surf f₀ e))
    have g : P.start σ b ≠ f (outerInk i₀) := fun l₁ =>
      (valid (pin := lanePin x l) P.proper σ).1 _ _ ab (m.2.trans l₁.symm)
    cases i₀
    · exact (h.ink ub k σ).resolve_left g
    exact (h.ink ub k σ).resolve_right g

end Xinghan.Joint
