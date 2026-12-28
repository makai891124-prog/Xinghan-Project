import FourteenColorPatchPort

/-! 同一双色分量若只能碰到第三点，触及的席位对外沿邻接封闭，并且只能使用这一对颜色。 -/

namespace Xinghan.Joint.ColorPatch

open Classical
open Xinghan.Reduction
open Xinghan.Shadow (Seat)
open Xinghan.Boundary (Color)
open Xinghan.Ten (Time Face)
open Xinghan.Kempe (Walk Two Link paint paint_in paint_out flip swap_proper component_closed)
open Xinghan.Fixed (Wheel switchCube)
open PulseField (cA cB cC cD table)
open RimPhase (state fringe phase)
open TenSlices (frame grid signs)
open SharedTruth (sample)
open IndependentFields (member)
open Chambers (tri)
open SoloClock (ab cd alternating)
open JointSlots (frame3)
open DiamondRead (pair pattern restricted same3)

variable {V : Type} {G : Graph V} {x y z u w v a b c : V} {l s : List V}
  {p q r t : V → Bool} {Y Z : Seat → V} {ρ τ : Seat → Bool} {i j : Time}
  {α β γ : Color} {f g : V → Color} {N : Int} {fs : List (Face V)}

def anchored (G : Graph V) (Y Z : Seat → V) (f : V → Color) (α β : Color) (x : V) :=
  rim G Y f α β x ∨
    ((∃ j, Link G.edge f α β x (Z j)) ∧
      (∀ j, Link G.edge f α β x (Z j) → port α β j) ∧
      ∀ j k, G.edge (Z j) (Z k) →
        (Link G.edge f α β x (Z j) ↔ Link G.edge f α β x (Z k)))

theorem upgrade (w : Wheel G v Y) (d : ¬DoubleUse G v) (a : fringe (cut G v) Y Z)
    (b : state (cut G v) Y p q) (e : α ≠ β) (h : pinned (cut G v) Y Z (pair p q) α β x) :
    anchored (cut G v) Y Z (pair p q) α β x := by
  by_cases z : rim (cut G v) Y (pair p q) α β x
  · exact .inl z
  refine .inr ⟨?_,fun j => (flipped a b e z j).2,?_⟩
  · obtain ⟨j,m⟩ := h
    exact ⟨j,m.resolve_left (fun t => z ⟨j,t⟩)⟩
  intro j k t
  rw [← (flipped a b e z j).1,← (flipped a b e z k).1]
  exact not_congr (PhaseSteps.phase_again w d a ⟨p,q,b,rfl⟩ ⟨_,_,swap_state b z,rfl⟩ t)

theorem avoid (a : fringe G Y Z) (b : state G Y p q) (e : α ≠ β)
    (h : pinned G Y Z (pair p q) α β x) (t : ∀ j, ¬port α β j) :
    rim G Y (pair p q) α β x := by
  apply Classical.byContradiction
  intro z
  obtain ⟨j,k|k⟩ := h
  · exact z ⟨j,k⟩
  exact t j ((flipped a b e z j).2 k)

theorem direct (h : anchored G Y Z f α β x)
    (m : ∀ j, port α β j → ∃ k, G.edge (Z j) (Z k) ∧ ¬port α β k) :
    rim G Y f α β x := by
  rcases h with r|⟨⟨j,t⟩,u,b⟩
  · exact r
  obtain ⟨k,e,d⟩ := m j (u j t)
  exact False.elim (d (u k ((b j k e).mp t)))

theorem ports (j : Seat) :
    ¬port cA cC j ∧ ¬port cA cD j ∧
    (port cA cB j ↔ j = .s) ∧ (port cB cC j ↔ j = .t) ∧
    (port cB cD j ↔ j = .r) ∧ (port cC cD j ↔ j = .p ∨ j = .q) := by
  cases j <;> simp [port,PhaseSteps.code,cA,cB,cC,cD]

theorem symmetric (α β : Color) (j : Seat) : port α β j ↔ port β α j := by
  unfold port
  exact or_comm

end Xinghan.Joint.ColorPatch
