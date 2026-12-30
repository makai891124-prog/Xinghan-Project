import RimProbeSwingTime

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {M : V → Fin 5 → Prop} {i j k l r : Fin 5} {g d : V → Fin 5}

variable {B : ℕ → V → Hue} {n : ℕ} {q y : Fin 5 → V} {β : Fin 5 → Bool}

variable {r₁ r₂ s : Hue} {P : V → Prop} {f : V → Hue}

lemma paint_other (f : V → Hue) (u : s ≠ r₁) (v : s ≠ r₂) (P : V → Prop) :
    fixedHue x f (Kempe.paint f r₁ r₂ P) s := by
  intro a _
  by_cases j : P a
  · rw [paint_in j]
    unfold Kempe.flip
    split_ifs <;> grind
  rw [paint_out j]

lemma paint_changes (u : r₁ ≠ r₂) (v : Two f r₁ r₂ a) (w : P a) :
    Kempe.paint f r₁ r₂ P a ≠ f a := by
  rw [paint_in w]
  rcases v with l|l
  · simp [Kempe.flip,l,u.symm]
  simp [Kempe.flip,l,u,u.symm]

variable [Fintype V]

theorem FullFan.free_uses_other
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B)
    (t : (holes R x).card < 5760) (m : threeSixes R S p)
    (i : a ≠ x) (u : r₁ ≠ r₂) (v : Two (B n) r₁ r₂ a)
    (e : ∀ j, ¬Link (omitAt R x) (B n) r₁ r₂ a (p j)) :
    sameAway x (Kempe.paint (B n) r₁ r₂ (Link (omitAt R x) (B n) r₁ r₂ a)) (B (n+10)) := by
  let U := Link (omitAt R x) (B n) r₁ r₂ a
  have w := component_closed (omitAt R x) (B n) r₁ r₂ a
  obtain ⟨l,d₁,d₂⟩ := orbit_mem.mp (b n).1
  have j (i) : ¬U (afterJoint q i) := by
    intro v
    obtain ⟨r,g⟩ := h.joint_anchor z k t m l u (w.inside v)
    exact e r (w.follows v g)
  have r := rim_rows.mpr (swap_proper (rim_rows.mp l) w)
  have g := h.column z k d b n (orbit_mem.mpr ⟨r,
    fun i => (paint_out (e _)).trans (d₁ i),fun i => (paint_out (j _)).trans (d₂ i)⟩)
  exact g.resolve_right fun l => paint_changes u v (show U a from Walk.start v) (l a i)

theorem FullFan.rest_anchored
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B)
    (t : (holes R x).card < 5760) (m : threeSixes R S p)
    (r : rests x B n) (i : a ≠ x) (u : r₁ ≠ r₂) (v : Two (B n) r₁ r₂ a) :
    ∃ j, Link (omitAt R x) (B n) r₁ r₂ a (p j) := by
  by_contra! e
  obtain ⟨s,g,j,l⟩ : ∃ s : Hue, s ≠ q2 ∧ s ≠ r₁ ∧ s ≠ r₂ :=
    (by decide : ∀ u v : Hue, ∃ s, s ≠ q2 ∧ s ≠ u ∧ s ≠ v) r₁ r₂
  have w := h.free_uses_other z k d b t m i u v e
  apply h.rest_moves_three z k c d b r s g
  intro a p
  rw [← w a p]
  exact paint_other (B n) j l _ a p
end Frontier

end Xinghan.Plane
