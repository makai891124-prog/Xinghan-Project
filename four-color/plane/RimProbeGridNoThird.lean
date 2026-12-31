import RimProbeGridType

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

/-- The exact list of completions when at most two letters occur outside. -/
theorem closestSolo.two_fills (p : closestSolo R z t x y x y) (m : fanFrame R S)
    (a : z x ≠ t x) (h : twoOutside z t) (l : S → Hue) :
    soloPaint R l x y ∧ respectsFixed z t l ↔ l = z ∨ l = t := by
  refine ⟨fun q => p.binary_fill m a h q.1 q.2,?_⟩
  rintro (rfl|rfl)
  · exact ⟨p.fst,fun _ _ => rfl⟩
  exact ⟨p.snd,fun _ v => v⟩

/-- Any extra refill forces a third colour in the common exterior. -/
theorem closestSolo.third_outside (p : closestSolo R z t x y x y) (m : fanFrame R S)
    (a : z x ≠ t x) (b : soloPaint R l x y) (f : respectsFixed z t l)
    (u : l ≠ z) (v : l ≠ t) (r s : Hue) :
    ∃ i, z i = t i ∧ z i ≠ r ∧ z i ≠ s := by
  by_contra! k
  have h : twoOutside z t := ⟨r,s,fun i e => or_iff_not_imp_left.mpr (k i e)⟩
  exact v ((p.binary_fill m a h b f).resolve_left u)
end Frontier

end Xinghan.Plane
