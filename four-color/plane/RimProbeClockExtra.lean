import RimProbeClockEdge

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

variable {B : ℕ → V → Hue}
variable {c₀ : Hue}

variable [Fintype V]

theorem ExtraAt.agree_if_sides (e : ExtraAt R x p q i v) (h : FullFan R x p)
    (z : MaximalNet R S) (k : ∀ j, JointAt p R x j (q j))
    (m : (friends R S (p i)).card = 6)
    (a : f ∈ orbitRows (holes R x) p (afterJoint q) s β)
    (l : g ∈ orbitRows (holes R x) p (afterJoint q) s β)
    (u : fixedHue x f g q1) (w : fixedHue x f g q3) : f v = g v := by
  have d : v ≠ x := fun n => e.fresh (base_mem.mpr (.inr (.inr (.inl n))))
  have t (j : V) (n : j ≠ x) (b : R j v) (r : f j = g j) (o : marked02 f j) :
      f v = g v := by
    apply one_near _ _ _ (u _ d) (w _ d) o (rim_rows.mp (orbit_mem.mp a).1 ⟨n,d,b⟩)
    rw [r]
    exact rim_rows.mp (orbit_mem.mp l).1 ⟨n,d,b⟩
  have y (j : Fin 5) : f (q j) = g (q j) := by
    simpa only [afterJoint,sub_add_cancel] using (orbit_at a (j-1)).trans (orbit_at l (j-1)).symm
  obtain ⟨r,s⟩ := e.sides h z k m
  rcases joint_protect a i with b|b|b
  · exact t _ (z.simple.diff _ _ (h.spoke i)).symm e.adj
      ((vertex_at a i).trans (vertex_at l i).symm) b
  · exact t _ (k i).2 r (y i) b
  exact t _ (k _).2 (z.simple.back _ _ s) (y _) b
end Frontier

end Xinghan.Plane
