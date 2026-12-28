import FourteenEventBudgetCut

/-! 沿闭路每次接触同一个原顶点，都使用这一组中同层的真实计数。因边界和第三点的颜色已固定，闭路上所有节点都来自更内层。 -/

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

theorem all {u w : Event V} (h : Travel (link G A N) u w es) :
    ∀ e ∈ es, link G A N e.1 e.2 := by
  induction h with
  | here => simp
  | next k _ ih =>
    intro e m
    rcases List.mem_cons.mp m with rfl|u
    · exact k
    exact ih e u

theorem halfSplit (a : table G Y N A) (g : tie A N u₁) :
    splitAt A N u₁.day u₁.point := by
  unfold tie at g
  intro c
  by_cases k : c = u₁.tone
  · exact Int.le_of_eq (by rw [k,g])
  have t := PulseField.clash a u₁.day u₁.point k
  omega

theorem deepSplit (a : table G Y N (grid G l Y Z ρ))
    (h : ∀ i, TenSlices.size G l Y Z ρ i = N)
    (f : fringe G Y Z) (k : splitAt (grid G l Y Z ρ) N i₀ x) :
    x ∈ l ∧ interior Y Z x := by
  have p := a.pos
  refine ⟨?_,TenSlices.excluded f (h _) p k⟩
  refine Classical.byContradiction fun t => ?_
  have e (c : Color) (d : c ≠ cA) : grid G l Y Z ρ i₀ x c = 0 := by
    have r := a.nn i₀ x c
    refine Classical.byContradiction fun m => ?_
    obtain ⟨u,i,v,j,_,y⟩ := (InsideSplit.seen _ _ _ _ _ _ _ _).mp
      (show 0 < grid G l Y Z ρ i₀ x c from by omega)
    rw [member.mp i _ t,member.mp j _ t] at y
    exact d y.symm
  have b := a.sum i₀ x
  rw [e cB (by decide),e cC (by decide),e cD (by decide)] at b
  have o := k cA
  omega

theorem deep (a : table G Y N (grid G l Y Z ρ))
    (h : ∀ i, TenSlices.size G l Y Z ρ i = N)
    (f : fringe G Y Z) (k : tie (grid G l Y Z ρ) N u₁) :
    u₁.point ∈ l ∧ interior Y Z u₁.point :=
  deepSplit a h f (halfSplit a k)

theorem three (a : table G Y N (grid G l Y Z ρ))
    (k : forked (grid G l Y Z ρ) N i₀ x) (c b : Color) :
    ∃ d, d ≠ c ∧ d ≠ b ∧ InsideSplit.option G l Y Z ρ i₀ x d := by
  refine Classical.byContradiction fun u => k.2 ⟨c,b,InsideSplit.fork a k.1 ?_⟩
  intro d h
  by_cases e : d = c
  · exact .inl e
  exact .inr (Classical.byContradiction fun t => u ⟨d,e,t,(InsideSplit.seen _ _ _ _ _ _ _ _).mp h⟩)

end Xinghan.Joint.PulseLoop
