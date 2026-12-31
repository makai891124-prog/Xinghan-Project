import RimProbeRiseBalance

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

variable {x y w : S} {σ : Hue → Hue}
variable {t l : S → Hue} {u v i j : S} {U : S → Prop}

def echoPaint (z : S → Hue) (x y i : S) : Hue :=
  if i = x then z y else z i

theorem echoPaint.solo (m : Neighbours R) (l : edgeLegal (arcPorts R S) z)
    (d : R x y) (q : ∀ j : S, R x j → z y = z j → j = y) :
    soloPaint R (echoPaint z x y) x y := by
  have n : y ≠ x := fun h => m.diff _ _ d (congrArg Subtype.val h.symm)
  refine ⟨d,by simp [echoPaint,n],?_⟩
  intro i j a k
  by_cases f : i = x
  · subst i
    have r : j ≠ x := fun h => m.diff _ _ a (congrArg Subtype.val h.symm)
    simp only [echoPaint,ite_eq_right r] at k
    exact .inl ⟨rfl,q j a k⟩
  by_cases g : j = x
  · subst j
    simp only [echoPaint,ite_eq_right f] at k
    exact .inr ⟨q i (m.back _ _ a) k.symm,rfl⟩
  simp only [echoPaint,ite_eq_right f,ite_eq_right g] at k
  exact False.elim ((arcPorts.proper m).mp l _ _ a k)

lemma echoPaint.choices (z t : S → Hue) (x y : S) (k : t x = z x) :
    twinChoice (echoPaint z x y) t z := by
  intro i
  by_cases a : i = x
  · exact .inr (by rw [a,k])
  exact .inl (by simp [echoPaint,a])

end Frontier

end Xinghan.Plane
