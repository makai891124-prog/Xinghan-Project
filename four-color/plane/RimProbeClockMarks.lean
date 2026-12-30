import RimProbeClockExtra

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

theorem ExtraAt.same_marks (e : ExtraAt R x p q i v) (h : FullFan R x p)
    (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B)
    (c : closedWord (holes R x) p (afterJoint q) β)
    (m : (friends R S (p i)).card = 6) (n : ℕ) :
    B (n+1) v = q2 ↔ B (n+1+10) v = q2 := by
  have a : v ≠ x := fun l => e.fresh (base_mem.mpr (.inr (.inr (.inl l))))
  by_cases r : rests x B (n+1)
  · exact r v a
  have t := (b (n+1+10)).1
  rw [loop_ten] at t
  rw [e.agree_if_sides h z k m (b (n+1)).1 t
      ((h.same_sides z k d b c n).1.mpr r) ((h.same_sides z k d b c (n+1)).2.mpr r)]

omit [Fintype V] in
lemma dialRun.three_marks (a : dialRun T p y x β B) (u : v ≠ x) (n : ℕ)
    (e : ∀ k, B (k+1) v = q2 ↔ B (k+1+10) v = q2) : B (n+2) v = B (n+2+10) v := by
  have r := ((a (n+1)).2 v u).1.symm.trans ((e n).trans ((a (n+1+10)).2 v u).1)
  have s := ((a (n+2)).2 v u).2.trans ((e (n+2)).trans ((a (n+2+10)).2 v u).2.symm)
  exact (by decide : ∀ i j : Hue, (i = q1 ↔ j = q1) → (i = q2 ↔ j = q2) →
    (i = q3 ↔ j = q3) → i = j) _ _ r (e (n+1)) s
end Frontier

end Xinghan.Plane
