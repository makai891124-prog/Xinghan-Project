import RimProbeEvenShield

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p y q : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue} {l d e : Hue} {n : ℕ} {B : ℕ → V → Hue} {β : Fin 5 → Bool}

open Xinghan.Ten

variable [Fintype V]
variable {s i j : Fin 5} {r l₁ l₂ : Hue}

theorem FullFan.shielded_pair
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B)
    (a₀ : a ≠ x) (t : l₁ ≠ l₂) (r : Two (B n) l₁ l₂ a)
    (m : shield lockB l₁ l₂ i)
    (e : ∀ j, ¬Link (omitAt R x) (B n) l₁ l₂ a (p j)) :
    ¬rests x B n ∧ movesOff x (B n) (B (n+10)) a ∧
      ((l₁ = q0 ∧ l₂ = q2) ∨ (l₁ = q2 ∧ l₂ = q0)) := by
  have w := h.shielded_move z k c d b a₀ t r m e
  have u : ¬rests x B n := by
    intro f
    obtain ⟨s,i,j,l⟩ : ∃ s : Hue, s ≠ q2 ∧ s ≠ l₁ ∧ s ≠ l₂ :=
      (by decide : ∀ u v : Hue, ∃ s, s ≠ q2 ∧ s ≠ u ∧ s ≠ v) l₁ l₂
    apply h.rest_moves_three z k c d b f s i
    intro v q
    rw [← w v q]
    exact paint_other (B n) j l _ v q
  have q := h.move_sides z k c d b u
  have y : Link (omitAt R x) (B n) l₁ l₂ a a := Walk.start r
  exact ⟨u,⟨a₀,fun l => paint_changes t r y ((w a a₀).trans l.symm)⟩,
    only_pair_trade _ _ _ _ t r ((w a a₀).symm.trans (paint_in y)) (q.1 _ a₀) (q.2 _ a₀)⟩

theorem FullFan.holds_pair
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B) (n : ℕ)
    (t : l₁ ≠ l₂) (m : shield lockB l₁ l₂ i)
    (g : ¬((l₁ = q0 ∧ l₂ = q2) ∨ (l₁ = q2 ∧ l₂ = q0))) :
    noFloat R S x (ringShift p (tickAt (loopTick n))) (B n) l₁ l₂ := by
  intro a y r
  by_contra! e
  have u (j) : ¬Link (omitAt R x) (B n) l₁ l₂ a (p j) := by
    let s := tickAt (loopTick n)
    have u := e (j-s)
    change ¬Link (omitAt R x) (B n) l₁ l₂ a (p (s+(j-s))) at u
    rwa [show s+(j-s)=j by simp] at u
  exact g (h.shielded_pair z k c d b (Finset.mem_erase.mp y).1 t r m u).2.2
end Frontier

end Xinghan.Plane
