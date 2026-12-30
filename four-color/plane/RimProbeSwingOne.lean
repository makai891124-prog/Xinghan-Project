import RimProbeSwingBand

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {M : V → Fin 5 → Prop} {i j k l r : Fin 5} {g d : V → Fin 5}

variable {B : ℕ → V → Hue} {n : ℕ} {q y : Fin 5 → V} {β : Fin 5 → Bool}

variable [Fintype V]

theorem FullFan.move_connected
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B)
    (u : ¬rests x B n) (l : movesOff x (B n) (B (n+10)) a) (v : V) :
    Link (omitAt R x) (B n) q0 q2 a v ↔ movesOff x (B n) (B (n+10)) v := by
  let U := Link (omitAt R x) (B n) q0 q2 a
  have w := h.move_band z k c d b u
  refine ⟨fun e => w.follows l e,fun m => ?_⟩
  have r (i) : ¬U (p i) := fun e => (w.follows l e).2 (b.ten_rim _ _).1
  have s (i) : ¬U (afterJoint q i) := fun e => (w.follows l e).2 (b.ten_rim _ _).2
  obtain ⟨o,d₁,d₂⟩ := orbit_mem.mp (b n).1
  have t := component_closed (omitAt R x) (B n) q0 q2 a
  have g := rim_rows.mpr (swap_proper (rim_rows.mp o) t)
  have e := h.column z k d b n (orbit_mem.mpr ⟨g,
    fun i => (paint_out (r _)).trans (d₁ i),fun i => (paint_out (s _)).trans (d₂ i)⟩)
  rcases e with j|j
  · by_contra f
    exact m.2 ((paint_out f).symm.trans (j v m.1))
  exact (paint_changes (by decide : q0 ≠ q2) (w.inside l) (show U a from Walk.start (w.inside l))
    (j a l.1)).elim

theorem FullFan.move_single
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B)
    (u : ¬rests x B n) :
    ∃ a, movesOff x (B n) (B (n+10)) a ∧
      (∀ i, ¬Link (omitAt R x) (B n) q0 q2 a (p i)) ∧
      (∀ v, Link (omitAt R x) (B n) q0 q2 a v ↔ movesOff x (B n) (B (n+10)) v) := by
  obtain ⟨a,l⟩ : ∃ a, movesOff x (B n) (B (n+10)) a := by
    by_contra! e
    apply u
    intro a t
    have i : B n a = B (n+10) a := by_contra fun r => e a ⟨t,r⟩
    rw [i]
  have p := h.move_connected z k c d b u l
  exact ⟨a,l,fun i v => ((p _).mp v).2 (b.ten_rim i n).1,p⟩
end Frontier

end Xinghan.Plane
