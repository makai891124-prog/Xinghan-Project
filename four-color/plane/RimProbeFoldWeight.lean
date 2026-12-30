import RimProbeFoldWindowTen

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}


variable {t : Time} {U₀ : V → Stamp} {Q H : ℕ → V → Hue}

variable [Fintype V]

theorem FullFan.sixty_six
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (b : dialRun (holes R x) p (afterJoint q) x β B) (n : ℕ) (g : recursTwenty x B) :
    66 ≤ ∑ j : Fin 10, (driftEdges R S x (B (n+j.val)) (B (n+j.val+10))).card := by
  obtain ⟨t,u⟩ := h.three_frames z b n g
  obtain ⟨i,j,l,e,f,d,r,s,w⟩ := passesThree.window (t:=t) g u
  have a : (66:ℕ) = ∑ m : Time, (6 + (if m=i then 2 else 0) +
      (if m=j then 2 else 0) + if m=l then 2 else 0) := by
    simp [Finset.sum_add_distrib]
  rw [a]
  apply Finset.sum_le_sum
  intro m _
  by_cases q : m=i
  · subst m
    simpa [e,f] using h.drift_eight z k b (n+i.val) (r.cut_size z b)
  by_cases y : m=j
  · subst m
    simpa [e.symm,d] using h.drift_eight z k b (n+j.val) (s.cut_size z b)
  by_cases v : m=l
  · subst m
    simpa [f.symm,d.symm] using h.drift_eight z k b (n+l.val) (w.cut_size z b)
  simpa [q,y,v] using h.drift_six z k b (n+m.val)
end Frontier

end Xinghan.Plane
