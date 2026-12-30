import RimProbeClockMarks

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

theorem ExtraAt.ten_fixed (e : ExtraAt R x p q i v) (h : FullFan R x p)
    (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B)
    (c : closedWord (holes R x) p (afterJoint q) β)
    (m : (friends R S (p i)).card = 6) (n : ℕ) :
    B n v = B (n+10) v := by
  have a : v ≠ x := fun l => e.fresh (base_mem.mpr (.inr (.inr (.inl l))))
  exact (h.twenty z k d b n v a).symm.trans
    ((b.three_marks a (n+18) (e.same_marks h z k d b c m)).trans
    (h.twenty z k d b (n+10) v a))

omit [Fintype V] in
theorem dialRun.ten_rim (a : dialRun T p (afterJoint q) x β B) (i : Fin 5) (n : ℕ) :
    B n (p i) = B (n+10) (p i) ∧ B n (q i) = B (n+10) (q i) := by
  have t := (a (n+10)).1
  rw [loop_ten] at t
  refine ⟨(vertex_at (a n).1 i).trans (vertex_at t i).symm,?_⟩
  simpa only [afterJoint,sub_add_cancel] using
    (orbit_at (a n).1 (i-1)).trans (orbit_at t (i-1)).symm
end Frontier

end Xinghan.Plane
