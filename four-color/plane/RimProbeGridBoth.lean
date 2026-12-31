import RimProbeGridLock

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
variable {I J H : Finset Hue} {r s : Hue}
variable {F : Finset S} {j₀ : S × S}

def twoOutside (z t : S → Hue) :=
  ∃ r s : Hue, ∀ i, z i = t i → z i = r ∨ z i = s

lemma twoOutside.rigid (h : twoOutside z t) (a : z i = t i) (b : z j = t j)
    (d : z i ≠ z j) (e : z i ≠ r) (f : z j ≠ r) : unshared z t r := by
  obtain ⟨k,l,w⟩ := h
  intro u n
  rcases w i a with hi|hi <;> rcases w j b with hj|hj
  · exact False.elim (d (hi.trans hj.symm))
  · rcases w u n with s|s
    · exact fun q => e ((hi.trans s.symm).trans q)
    exact fun q => f ((hj.trans s.symm).trans q)
  · rcases w u n with s|s
    · exact fun q => f ((hj.trans s.symm).trans q)
    exact fun q => e ((hi.trans s.symm).trans q)
  exact False.elim (d (hi.trans hj.symm))

lemma unshared.acted {u₀ : Hue} (d : unshared z t r) (g : unshared z t s)
    (h : Equiv.swap r s u₀ ≠ u₀) : unshared z t u₀ := by
  intro j n e
  rw [←e] at h
  exact h (Equiv.swap_apply_of_ne_of_ne (d j n) (g j n))
end Frontier

end Xinghan.Plane
