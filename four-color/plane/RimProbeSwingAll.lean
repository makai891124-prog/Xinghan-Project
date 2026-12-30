import RimProbeSwingOne

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {M : V → Fin 5 → Prop} {i j k l r : Fin 5} {g d : V → Fin 5}

variable {B : ℕ → V → Hue} {n : ℕ} {q y : Fin 5 → V} {β : Fin 5 → Bool}

variable {r₁ r₂ : Hue}

lemma two_reversed {f : V → Hue} (l : Link R f r₁ r₂ a b) : Link R f r₂ r₁ a b := by
  induction l with
  | start h => exact Walk.start h.symm
  | step _ t u ih => exact Walk.step ih t u.symm

lemma only_pair_trade : ∀ a b r s : Hue, r ≠ s → (a = r ∨ a = s) →
    b = Kempe.flip r s a → (a = q1 ↔ b = q1) → (a = q3 ↔ b = q3) →
    ((r = q0 ∧ s = q2) ∨ (r = q2 ∧ s = q0)) := by decide

variable [Fintype V]

theorem FullFan.free_exact
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B)
    (t : (holes R x).card < 5760) (m : threeSixes R S p)
    (i : a ≠ x) (u : r₁ ≠ r₂) (v : Two (B n) r₁ r₂ a) :
    (∀ j, ¬Link (omitAt R x) (B n) r₁ r₂ a (p j)) ↔
    ¬rests x B n ∧ B n a ≠ B (n+10) a ∧
      ((r₁ = q0 ∧ r₂ = q2) ∨ (r₁ = q2 ∧ r₂ = q0)) := by
  constructor
  · intro e
    have r : ¬rests x B n := by
      intro l
      obtain ⟨j,t⟩ := h.rest_anchored z k c d b t m l i u v
      exact e j t
    have w := h.free_uses_other z k d b t m i u v e a i
    have j := h.move_sides z k c d b r
    have l : Link (omitAt R x) (B n) r₁ r₂ a a := Walk.start v
    exact ⟨r,fun y => paint_changes u v l (w.trans y.symm),only_pair_trade _ _ _ _ u v
      (w.symm.trans (paint_in l)) (j.1 _ i) (j.2 _ i)⟩
  rintro ⟨l,j,e⟩ d₁ e₁
  apply (h.move_connected z k c d b l (a:=a) ⟨i,j⟩ (p d₁) |>.mp ?_).2 (b.ten_rim d₁ n).1
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact e₁
  exact two_reversed e₁
end Frontier

end Xinghan.Plane
