import RimProbeQuartetWide

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}

variable [Fintype V]

theorem FullFan.sixty_two

    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (b : dialRun (holes R x) p (afterJoint q) x β B) (n : ℕ) :
    62 ≤ ∑ j : Fin 10, (driftEdges R S x (B (n+j.val)) (B (n+j.val+10))).card := by
  obtain ⟨i,r,_⟩ := h.drift_wide z b n
  have w : (62:ℕ) = ∑ j : Fin 10, (6 + if j=i then 2 else 0) := by
    simp [Finset.sum_add_distrib]
  rw [w]
  apply Finset.sum_le_sum
  intro j _
  by_cases t : j=i
  · subst j
    simpa using h.drift_eight z k b (n+i.val) r
  simpa [t] using h.drift_six z k b (n+j.val)
end Frontier

end Xinghan.Plane
