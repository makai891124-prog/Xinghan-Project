import Orbit

/-!
# 同图上的五步回返
一圈只保证起读点回到原处。物理位置不随起读点移动。
-/

namespace Xinghan.Fixed

open Xinghan.Reduction
open Xinghan.Shadow (Seat Ink Chart atSeat next raw tau)
open Xinghan.Shadow.Seat Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Link Walk Two)

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {o : Seat} {f : Ink → Color} {c : V → Color}

def lap {X : Type} (step : X → X) (z : X) := step (step (step (step (step z))))

theorem jump_five (o : Seat) : lap jump o = o := by cases o <;> rfl

theorem lap_read (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) :
    root w (lap (tick w hs) z) = root w z ∧
    ink w (lap (tick w hs) z) = ink w z ∘ tau := by
  have ro := fun y => (tick_read w hs bad y).1
  have co := fun y => (tick_read w hs bad y).2
  constructor
  · simp only [lap, ro]
    exact jump_five _
  · funext j
    simp only [lap, co, Function.comp_apply, Shadow.tau_four]

theorem lap_changed (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) :
    (lap (tick w hs) z).val (x (root w z)) ≠ z.val (x (root w z)) := by
  obtain ⟨ro,co⟩ := lap_read w hs bad z
  have old := actual w bad z
  have now := (actual w bad (lap (tick w hs) z)).read p
  rw [ro,co] at now
  intro h
  have eq : ink w z C = ink w z A := now.symm.trans (h.trans (old.read p))
  exact nomatch old.separate eq

/-- 对每一份真实着色，任一顶点都有唯一的相对色名。 -/
theorem named {u : Shadow.Word} (chart : Chart u o f) (d : Color) :
    ∃ i, f i = d := by
  have undo (a) : Shadow.dye (Shadow.decode a) = a := by
    obtain ⟨_|_,_|_⟩ := a <;> rfl
  have inj (a b) (e : f (Shadow.decode a) = f (Shadow.decode b)) : a = b :=
    (undo a).symm.trans ((congrArg Shadow.dye (chart.separate e)).trans (undo b))
  obtain ⟨i,hi⟩ := Boundary.onto_of_inj (f ∘ Shadow.decode) inj d
  exact ⟨_,hi⟩

/-- 对同一实点，记录本步是否实际触及它。 -/
abbrev Touched (w : Wheel G v x) (z : State G v l) :=
  Block G v x (root w z) (ink w z) z.val

theorem touched_seat (w : Wheel G v x) (bad : ¬ DoubleUse G v)
    (z : State G v l) (j : Seat) :
    Touched w z (pos x (root w z) j) ↔ j = p := by
  have h := actual w bad z
  exact boundary_block w h (fun b => bad (collision_wins w z.property.1 h b)) j

theorem q_next (x : Seat → V) (o : Seat) : pos x (jump o) s = pos x o q :=
  congrArg x (Shadow.reindex o s s)

theorem touch_miss (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) :
    ¬ Touched w (tick w hs z) (pos x (root w z) q) := by
  rw [← q_next, ← (tick_read w hs bad z).1]
  intro h
  exact nomatch (touched_seat w bad _ _).mp h

end Xinghan.Fixed
