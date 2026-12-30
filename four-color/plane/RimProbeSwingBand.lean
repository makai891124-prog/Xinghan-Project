import RimProbeSwingPath

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {M : V → Fin 5 → Prop} {i j k l r : Fin 5} {g d : V → Fin 5}

variable {B : ℕ → V → Hue} {n : ℕ} {q y : Fin 5 → V} {β : Fin 5 → Bool}

variable {f g₁ : V → Hue}

def movesOff (x : V) (f g : V → Hue) (v : V) : Prop := v ≠ x ∧ f v ≠ g v

lemma fixedHue.band (u : fixedHue x f g₁ q1) (w : fixedHue x f g₁ q3)
    (r : Proper (omitAt R x) f) (s : Proper (omitAt R x) g₁) :
    Kempe.Closed (omitAt R x) f q0 q2 (movesOff x f g₁) where
  inside := by
    intro a e
    exact (by decide : ∀ a b : Hue, (a = q1 ↔ b = q1) → (a = q3 ↔ b = q3) →
      a ≠ b → a = q0 ∨ a = q2) _ _ (u _ e.1) (w _ e.1) e.2
  next := by
    intro a b e j k
    refine ⟨j.elim (fun t => t.2.1) (fun t => t.1),fun l => ?_⟩
    apply e.2
    refine one_near _ _ _ (u _ e.1) (w _ e.1) k ?_ ?_
    · exact j.elim (fun t => (r t).symm) (fun t => r t)
    rw [l]
    exact j.elim (fun t => (s t).symm) (fun t => s t)

variable [Fintype V]

theorem FullFan.move_sides
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B)
    (u : ¬rests x B n) :
    fixedHue x (B n) (B (n+10)) q1 ∧ fixedHue x (B n) (B (n+10)) q3 := by
  refine ⟨?_,(h.same_sides z k d b c n).2.mpr u⟩
  have v : ¬rests x B (n+19+1) := by
    intro l
    apply u
    intro a s
    have w := l a s
    rw [show n+19+1 = n+20 by omega,show n+20+10 = n+10+20 by omega,
      h.twenty z k d b n a s,h.twenty z k d b (n+10) a s] at w
    exact w
  intro a s
  have w := (h.same_sides z k d b c (n+19)).1.mpr v a s
  rw [show n+19+1 = n+20 by omega,show n+20+10 = n+10+20 by omega,
    h.twenty z k d b n a s,h.twenty z k d b (n+10) a s] at w
  exact w

theorem FullFan.move_band
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B)
    (u : ¬rests x B n) :
    Kempe.Closed (omitAt R x) (B n) q0 q2 (movesOff x (B n) (B (n+10))) := by
  obtain ⟨l,r⟩ := h.move_sides z k c d b u
  exact l.band r (rim_rows.mp (orbit_mem.mp (b n).1).1) (rim_rows.mp (orbit_mem.mp (b (n+10)).1).1)
end Frontier

end Xinghan.Plane
