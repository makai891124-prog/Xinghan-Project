import RimProbeClockStart

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

variable {j : Fin 5} {c d : Bool}


variable {U W J : Finset V}

variable {l r₀ : Hue}

variable {γ δ η : Fin 5 → Bool}

open Xinghan.Ten
variable {J : V → Stamp} {A : Time → V → Hue}

variable [Fintype V] {B : ℕ → V → Hue}

theorem FullFan.difference_site (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B)
    (c : closedWord (holes R x) p (afterJoint q) β)
    (n : ℕ) (m : tickAt (loopTick (n+1)) = s)
    (r : ¬ rests x B (n+1)) (u : v ≠ x) (e : B (n+1) v ≠ B (n+1+10) v)
    (a : R (p i) v) :
    6 < (friends R S (p i)).card ∧ (i = s ∨ i = s+4) := by
  refine ⟨lt_of_not_ge (fun w => e (h.low_fixed z k d b c w _ _ u a)),?_⟩
  have y := (b.ten_rim i (n+1)).1
  have l : ¬marked02 (B (n+1)) (p i) := by
    intro w
    apply e
    have g : omitAt R x (p i) v := ⟨(z.simple.diff _ _ (h.spoke i)).symm,u,a⟩
    apply one_near _ _ _ ((h.same_sides z k d b c n).1.mpr r _ u)
      ((h.same_sides z k d b c (n+1)).2.mpr r _ u) w
    · exact rim_rows.mp (orbit_mem.mp (b (n+1)).1).1 g
    rw [y]
    exact rim_rows.mp (orbit_mem.mp (b (n+1+10)).1).1 g
  unfold marked02 at l
  rw [vertex_at (b (n+1)).1,m] at l
  exact (by decide : ∀ i s : Fin 5, ¬(lockB (i-s) = q0 ∨ lockB (i-s) = q2) →
    i = s ∨ i = s+4) _ _ l

def insideTwo (R : V → V → Prop) (x : V) (p : Fin 5 → V) (v : V) : Prop :=
  v ≠ x ∧ (∀ i, v ≠ p i) ∧ ∀ i, ¬R (p i) v

theorem FullFan.deep_only (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B)
    (c : closedWord (holes R x) p (afterJoint q) β)
    (m : (friends R S (p s)).card ≤ 6) (a : (friends R S (p (s+4))).card ≤ 6) :
    ∃ j, ¬ rests x B j ∧ ∀ v, v ≠ x → B j v ≠ B (j+10) v → insideTwo R x p v := by
  obtain ⟨n,y,e⟩ := h.changes_at z k d b c s
  refine ⟨n+1,e,fun v u w => ⟨u,fun i t => ?_,fun i t => ?_⟩⟩
  · subst v
    exact w (b.ten_rim _ _).1
  obtain ⟨l,r⟩ := h.difference_site z k d b c n y e u w t
  rcases r with rfl|rfl
  · exact (not_lt_of_ge m) l
  exact (not_lt_of_ge a) l
end Frontier

end Xinghan.Plane
