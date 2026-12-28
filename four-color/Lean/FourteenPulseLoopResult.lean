import FourteenPulseLoopWind

/-! 若每层每个内部顶点至多出现两色，负闭路不可免。若在某一道切口上找不到任何对半传递，则必有不能由两色解释的分歧格。 -/

namespace Xinghan.Joint.PulseLoop

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Xinghan.Fixed (Wheel pos)
open Xinghan.Shadow (atSeat next)
open Xinghan.Ten (Time Stamp outer recent Sparse Pair Triangle winding integer_lift)
open Xinghan.Flux (surface_iff)
open SquareTurn (compatible)
open Chambers (tri)
open TwinField (patch)
open TwinNumbers (beyond)
open OuterKernel (trace)
open RimPhase (state fringe phase roll tick track rooted)
open PhaseSteps (code wheel onward five_tick)
open SignedSum (acc mark change exchange marked)
open PhaseMass (mass)
open Xinghan.Fixed (switchCube cube_nodup)
variable {p q r t : V → Bool} {Z : Seat → V} {ρ τ : Seat → Bool}
  {i₁ i₂ : Seat} {i₀ j₀ : Time} {c₁ c₂ : Color} {N : Int}
  {A : Time → V → Color → Int} {f : Face V}

open PulseField (cA cB cC cD table quiet splitAt)
variable {B C : (V → Bool) → (V → Bool) → Prop} {X : Type} {s₀ : List X}
  {F H₀ : X → Int} {R : (V → Bool) → (V → Bool) → Int}

open PulseMass (count cell live)
open Xinghan.Fixed (turn)
open Xinghan.Shadow (back redo undo)

open TenSlices (frame signs grid interior)
open IndependentFields (member)
open PulseField (peaks)

variable {R₀ : X → X → Prop} {W₀ : X → X → Int}
  {H₁ : Time → V → Color → Prop} {g : Time → V → Color}
  {i₃ : Time}

open EqualEvents (Event spot tie link clash carry changeBit forked)
variable {u₁ w₁ z₁ : Event V} {ψ : Event V → Int} {es : List (Edge (Event V))}

variable {K : (V → Bool) → (V → Bool) → Prop} {η : Seat → Bool}

open SharedTruth (date happens sample spread Chain nextDay)
variable {T : Chain V} {n₀ m₀ : Nat}

open TimeTrace (lag)
variable {s₁ : List (Edge (Event V))} {α : Int}

open EventBudget (flux crossing stays)
variable {i₄ : Time}

theorem binary (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (m : 0 < mass (cut G v) l Y Z ρ)
    (s : Surface (cut G v).edge Y fs) (r : InsideSplit.narrow (cut G v) l Y Z ρ) :
    ∃ u es k, windingCycle (cut G v) l Y Z ρ u es k := by
  rcases either n w d a m s with ⟨i,x,j,t,_,p⟩|k
  · obtain ⟨c,b,h⟩ := r i x j t
    obtain ⟨e,u,v,g⟩ := p c b
    exact False.elim ((h e g).elim u v)
  exact k

theorem crosses (h : windingCycle G l Y Z ρ u₁ es α) (i : Time) :
    ∃ e ∈ es, flux i e.1 e.2 ≠ 0 := by
  refine Classical.byContradiction fun b => h.nonzero ?_
  rw [← h.cuts i]
  exact SignedSum.zero (fun e m => Classical.byContradiction fun k => b ⟨e,m,k⟩)

theorem across (p : link G A N u₁ w₁) (k : flux i₀ u₁ w₁ ≠ 0) :
    (u₁.day = i₀ ∧ (u₁.tone = cB ∨ u₁.tone = cC)) ∨
      (w₁.day = i₀ ∧ (w₁.tone = cB ∨ w₁.tone = cC)) := by
  rcases p.2.2 with e|e|e
  · simp [flux,e.1] at k
  · right
    have f : u₁.day ≠ w₁.day := by rw [e.1]; exact EqualEvents.diff _
    rw [flux,ite_eq_right f,ite_eq_left e.1] at k
    refine ⟨Classical.byContradiction fun b => k (ite_eq_right b),?_⟩
    exact e.2.2.elim (fun p => .inl p.2) (fun p => .inr p.2)
  left
  have f : u₁.day ≠ w₁.day := by rw [e.1]; exact Ne.symm (EqualEvents.diff _)
  have b := (TimeTrace.plus e).1
  have r : w₁.day ≠ u₁.day + 1 := by
    intro z
    rw [lag,ite_eq_right f,ite_eq_left z] at b
    omega
  rw [flux,ite_eq_right f,ite_eq_right r] at k
  refine ⟨Classical.byContradiction fun z => k (ite_eq_right z),?_⟩
  exact e.2.2.elim (fun p => .inl p.2) (fun p => .inr p.2)

theorem perLayer (h : windingCycle G l Y Z ρ u₁ es α) (i : Time) :
    ∃ x, x ∈ l ∧ interior Y Z x ∧
    (2 * grid G l Y Z ρ i x cB = mass G l Y Z ρ ∨
      2 * grid G l Y Z ρ i x cC = mass G l Y Z ρ) := by
  obtain ⟨e,m,k⟩ := crosses h i
  have p := all h.circuit.1 e m
  have y := h.inside e m
  rcases across p k with ⟨j,b⟩|⟨j,b⟩
  · refine ⟨e.1.point,y.1,y.2.1,?_⟩
    have g := p.1
    unfold tie at g
    rw [j] at g
    rcases b with b|b <;> rw [b] at g
    · exact .inl g
    exact .inr g
  refine ⟨e.2.point,y.2.2.1,y.2.2.2,?_⟩
  have g := p.2.1
  unfold tie at g
  rw [j] at g
  rcases b with b|b <;> rw [b] at g
  · exact .inl g
  exact .inr g

end Xinghan.Joint.PulseLoop
